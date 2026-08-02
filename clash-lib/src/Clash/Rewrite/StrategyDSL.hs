{-|
  Copyright  :  (C) 2026, QBayLogic B.V.
  License    :  BSD2 (see the file LICENSE)
  Maintainer :  QBayLogic B.V. <devops@qbaylogic.com>

  A pure description language for rewrite strategies. A strategy written in
  this DSL is compiled — once, when the strategy value is built, by
  "Clash.Rewrite.StrategyDSL.Compile" — into a fused traversal that matches
  each node's constructor once and runs only the transformations registered
  for that constructor.

  The DSL has two layers:

  * 'Step': what runs at a single node inside a fused traversal — an ordered
    'chain' of transformations, sequencing and success/failure conditionals
    between chain segments, or a whole 'nested' strategy embedded as one node
    action.

  * 'Strat': a complete strategy — fused traversals over a 'Step', whole-term
    passes, and the usual combinators ('>->', '!->', '>-!', '>-!->',
    'repeatR') between them.
-}

{-# LANGUAGE DisambiguateRecordFields #-}
{-# LANGUAGE DuplicateRecordFields #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE NoFieldSelectors #-}
{-# LANGUAGE OverloadedRecordDot #-}
{-# LANGUAGE QuasiQuotes #-}

module Clash.Rewrite.StrategyDSL
  ( -- * Transformation metadata
    Constructor (..)
  , TransformationWorker (..)
  , workerConstructor
  , Transformation (..)
  , toTransformation
  , anyConstructor
  , named
    -- ** Worker builders: workers receiving the constructor's fields
  , onVar
  , onData
  , onLiteral
  , onPrim
  , onLam
  , onTyLam
  , onApp
  , onTyApp
  , onLet
  , onCase
  , onCast
  , onTick
    -- ** Worker builders: workers receiving the node itself
    -- $nodeWorkers
  , onVarNode
  , onPrimNode
  , onAppNode
  , onTyAppNode
  , onLetNode
  , onTickNode
    -- * Node layer
  , Step (..)
  , chain
  , one
  , nested
    -- * Strategy layer
  , Strat (..)
  , topdown
  , bottomup
  , topdownFix
  , topdownSuc
  , innerMost
  , pass
  , callStrategy
  , repeatR
    -- * Combinators
  , Strategic (..)
  , (>-!->)
  , ToStep (..)
  ) where

import Clash.Core.DataCon (DataCon)
import Clash.Core.Literal (Literal)
import Clash.Core.Term (Alt, Bind, PrimInfo, Term, TickInfo)
import Clash.Core.Type (Type)
import Clash.Core.Var (Id, TyVar)
import Clash.Rewrite.Types (Rewrite, RewriteMonad, TransformContext)

import qualified Clash.Util.Interpolate as I

-- | One 'Clash.Core.Term.Term' constructor.
data Constructor
  = CVar | CData | CLiteral | CPrim | CLam | CTyLam
  | CApp | CTyApp | CLet | CCase | CCast | CTick
  deriving (Eq, Ord, Show, Enum, Bounded)

-- | A single function separated by the constructor it fires on. Note that this
-- isn't a single transformation per se, as one transformation might fire on
-- multiple constructors. 'Transformation' ties together multiple workers into
-- a single transformation.
--
-- The @On*@ workers receive the matched node (to return on the unchanged path
-- with sharing intact) followed by the constructor's fields; the dispatch code
-- built by "Clash.Rewrite.StrategyDSL.Compile" only invokes a worker on a node
-- of its constructor.
data TransformationWorker extra
  = OnVar     !(TransformContext -> Term -> Id -> RewriteMonad extra Term)
  | OnData    !(TransformContext -> Term -> DataCon -> RewriteMonad extra Term)
  | OnLiteral !(TransformContext -> Term -> Literal -> RewriteMonad extra Term)
  | OnPrim    !(TransformContext -> Term -> PrimInfo -> RewriteMonad extra Term)
  | OnLam     !(TransformContext -> Term -> Id -> Term -> RewriteMonad extra Term)
  | OnTyLam   !(TransformContext -> Term -> TyVar -> Term -> RewriteMonad extra Term)
  | OnApp     !(TransformContext -> Term -> Term -> Term -> RewriteMonad extra Term)
  | OnTyApp   !(TransformContext -> Term -> Term -> Type -> RewriteMonad extra Term)
  | OnLet     !(TransformContext -> Term -> Bind Term -> Term -> RewriteMonad extra Term)
  | OnCase    !(TransformContext -> Term -> Term -> Type -> [Alt] -> RewriteMonad extra Term)
  | OnCast    !(TransformContext -> Term -> Term -> Type -> Type -> RewriteMonad extra Term)
  | OnTick    !(TransformContext -> Term -> TickInfo -> Term -> RewriteMonad extra Term)
  | Worker !Constructor !(Rewrite extra)
  -- ^ A worker that fires only at the given constructor, like the
  -- per-constructor workers above, but receives the whole node instead of its
  -- deconstructed fields. For transformations that decompose the node
  -- themselves, e.g. by collecting the entire application spine rather than
  -- one @App@ layer.
  | AnyWorker !(Rewrite extra)
  -- ^ A worker applied to all constructors. Sometimes useful as an escape
  -- hatch, for a transformation whose firing condition lives in the
  -- 'TransformContext' rather than the constructor (@topLet@). Mutually
  -- exclusive with the other workers.

-- | The constructor a worker is registered at; 'Nothing' for 'AnyWorker'.
workerConstructor :: TransformationWorker extra -> Maybe Constructor
workerConstructor worker = case worker of
  OnVar{}     -> Just CVar
  OnData{}    -> Just CData
  OnLiteral{} -> Just CLiteral
  OnPrim{}    -> Just CPrim
  OnLam{}     -> Just CLam
  OnTyLam{}   -> Just CTyLam
  OnApp{}     -> Just CApp
  OnTyApp{}   -> Just CTyApp
  OnLet{}     -> Just CLet
  OnCase{}    -> Just CCase
  OnCast{}    -> Just CCast
  OnTick{}    -> Just CTick
  Worker con _ -> Just con
  AnyWorker{} -> Nothing

-- | Single, named transformation. Can consist of multiple workers (see
-- 'TransformationWorker').
data Transformation extra = Transformation
  { name :: !String
  -- ^ Canonical name, used for debug tracing, transformation counters, and
  -- the rewrite history.
  , workers :: ![TransformationWorker extra]
  }

-- | Declare a transformation's workers. The worker list must be non-empty,
-- may register at most one worker per constructor, and may not mix 'AnyWorker'
-- with per-constructor workers: a transformation either fires at any
-- constructor or at specific ones, never both.
toTransformation
  :: String -> [TransformationWorker extra] -> Transformation extra
toTransformation name workers
  | null workers
  = error [I.i|Internal error: toTransformation: #{name} declares no workers|]
  | any isAnyWorker workers, any (not . isAnyWorker) workers
  = error [I.i|
      Internal error: toTransformation: #{name}: AnyWorker is mutually
      exclusive with per-constructor workers
    |]
  | length (filter isAnyWorker workers) > 1
  = error [I.i|Internal error: toTransformation: #{name}: duplicate AnyWorker|]
  | Just con <- firstDuplicateConstructor workers
  = error [I.i|
      Internal error: toTransformation: #{name}: duplicate worker for #{con}
    |]
  | otherwise
  = Transformation name workers
 where
  isAnyWorker AnyWorker{} = True
  isAnyWorker _ = False

  firstDuplicateConstructor = go []
   where
    go _ [] = Nothing
    go seen (worker : rest) = case workerConstructor worker of
      Just con
        | con `elem` seen -> Just con
        | otherwise -> go (con : seen) rest
      Nothing -> go seen rest

-- | Declare a transformation that fires at any constructor. See 'AnyWorker'.
anyConstructor :: String -> Rewrite extra -> Transformation extra
anyConstructor name worker = Transformation name [AnyWorker worker]

-- | Give a transformation a different name; used for deliberate debug
-- aliases of a transformation that runs at several strategy positions (the
-- transformation counters and rewrite history key on the name).
named :: String -> Transformation extra -> Transformation extra
named alias transformation = transformation { name = alias }

onVar :: (TransformContext -> Term -> Id -> RewriteMonad extra Term) -> [TransformationWorker extra]
onVar = pure . OnVar

onData :: (TransformContext -> Term -> DataCon -> RewriteMonad extra Term) -> [TransformationWorker extra]
onData = pure . OnData

onLiteral :: (TransformContext -> Term -> Literal -> RewriteMonad extra Term) -> [TransformationWorker extra]
onLiteral = pure . OnLiteral

onPrim :: (TransformContext -> Term -> PrimInfo -> RewriteMonad extra Term) -> [TransformationWorker extra]
onPrim = pure . OnPrim

onLam :: (TransformContext -> Term -> Id -> Term -> RewriteMonad extra Term) -> [TransformationWorker extra]
onLam = pure . OnLam

onTyLam :: (TransformContext -> Term -> TyVar -> Term -> RewriteMonad extra Term) -> [TransformationWorker extra]
onTyLam = pure . OnTyLam

onApp :: (TransformContext -> Term -> Term -> Term -> RewriteMonad extra Term) -> [TransformationWorker extra]
onApp = pure . OnApp

onTyApp :: (TransformContext -> Term -> Term -> Type -> RewriteMonad extra Term) -> [TransformationWorker extra]
onTyApp = pure . OnTyApp

onLet :: (TransformContext -> Term -> Bind Term -> Term -> RewriteMonad extra Term) -> [TransformationWorker extra]
onLet = pure . OnLet

onCase :: (TransformContext -> Term -> Term -> Type -> [Alt] -> RewriteMonad extra Term) -> [TransformationWorker extra]
onCase = pure . OnCase

onCast :: (TransformContext -> Term -> Term -> Type -> Type -> RewriteMonad extra Term) -> [TransformationWorker extra]
onCast = pure . OnCast

onTick :: (TransformContext -> Term -> TickInfo -> Term -> RewriteMonad extra Term) -> [TransformationWorker extra]
onTick = pure . OnTick

-- $nodeWorkers
-- Only the constructors an application spine can start with, or that spine
-- transformations otherwise register at, have @on*Node@ builders; extend the
-- list when a transformation needs another one.

onVarNode, onPrimNode, onAppNode, onTyAppNode, onLetNode,
  onTickNode :: Rewrite extra -> [TransformationWorker extra]
onVarNode   = pure . Worker CVar
onPrimNode  = pure . Worker CPrim
onAppNode   = pure . Worker CApp
onTyAppNode = pure . Worker CTyApp
onLetNode   = pure . Worker CLet
onTickNode  = pure . Worker CTick

-- | What runs at a single node inside a fused traversal.
data Step extra
  = Chain [Transformation extra]
  -- ^ One constructor match dispatches the members registered for that
  -- constructor, in list order. Equivalent to the sequential
  -- @apply n1 t1 '>->' apply n2 t2 …@ chain over those members: after a
  -- member changes the term, the remaining members re-guard on the changed
  -- term through their full worker tables (the /guarded suffix/); members
  -- registered only for other constructors wait for the traversal's next
  -- dispatch.
  | SeqS (Step extra) (Step extra)
  -- ^ '>->' at the node: the right side re-dispatches on the left side's
  -- result.
  | OnChangeS (Step extra) (Step extra)
  -- ^ '!->' at the node: the right side runs only when the left side
  -- signaled change.
  | OnNoChangeS (Step extra) (Step extra)
  -- ^ '>-!' at the node: the right side runs only when the left side did
  -- not signal change.
  | EmbedS (Strat extra)
  -- ^ A whole strategy as one node action.

-- | A complete rewriting strategy.
data Strat extra
  = TopDown (Step extra)
  -- ^ Fused 'Clash.Rewrite.Combinators.topdownR': repeat the step at each
  -- node until it no longer fires, then descend.
  | BottomUp (Step extra)
  -- ^ Fused 'Clash.Rewrite.Combinators.bottomupR': descend first, run the
  -- step once on the rebuilt node.
  | TopDownFix (Step extra)
  -- ^ Fused 'Clash.Rewrite.Combinators.topdownFixR'. Mind its soundness
  -- precondition (Note [topdownFixR] in "Clash.Rewrite.Combinators").
  | TopDownSuc (Step extra)
  -- ^ Fused 'Clash.Rewrite.Combinators.topdownSucR': stop at the first
  -- success, neither repeating nor descending below it.
  | InnerMost (Step extra)
  -- ^ Fused 'Clash.Rewrite.Combinators.innerMost': bottom-up; when the step
  -- fires, re-traverse the result until the innermost fixpoint is reached.
  | Pass String (Rewrite extra)
  -- ^ A whole-term pass: @apply \<name\> \<rewrite\>@, for transformations
  -- that traverse the term themselves (@makeANF@, @etaExpansionTL@, …).
  | CallStrategy (Rewrite extra)
  -- ^ An already-compiled strategy embedded as-is, typically the compiled
  -- binding of another strategy spec.
  | Seq (Strat extra) (Strat extra)            -- ^ '>->'
  | DeepSeqS (Strat extra) (Strat extra)       -- ^ '>-!->'
  | OnChange (Strat extra) (Strat extra)       -- ^ '!->'
  | OnNoChange (Strat extra) (Strat extra)     -- ^ '>-!'
  | Repeat (Strat extra)                       -- ^ 'repeatR'

-- | Things that can be used where a 'Step' is expected; a bare
-- 'Transformation' lifts to a singleton 'chain'.
class ToStep s where
  toStep :: s extra -> Step extra

instance ToStep Step where
  toStep = id

instance ToStep Transformation where
  toStep = one

-- | An ordered chain of transformations, dispatched per constructor. See
-- 'Chain'.
chain :: [Transformation extra] -> Step extra
chain = Chain

-- | A singleton 'chain', for use as an operand of the node-level operators.
one :: Transformation extra -> Step extra
one = Chain . pure

-- | Embed a whole strategy as a single node action.
nested :: Strat extra -> Step extra
nested = EmbedS

topdown, bottomup, topdownFix, topdownSuc, innerMost
  :: ToStep s => s extra -> Strat extra
topdown    = TopDown . toStep
bottomup   = BottomUp . toStep
topdownFix = TopDownFix . toStep
topdownSuc = TopDownSuc . toStep
innerMost  = InnerMost . toStep

-- | A whole-term pass, run as @apply \<name\> \<rewrite\>@.
pass :: String -> Rewrite extra -> Strat extra
pass = Pass

-- | Embed an already-compiled strategy, by its compiled binding.
callStrategy :: Rewrite extra -> Strat extra
callStrategy = CallStrategy

-- | Keep applying a strategy until it no longer fires.
repeatR :: Strat extra -> Strat extra
repeatR = Repeat

infixr 6 >->
infixr 5 !->
infixr 5 >-!

-- | The combinators shared by both DSL layers. Fixities match
-- "Clash.Rewrite.Combinators"; a strategy spec module should import only
-- this module, so the names are unambiguous there.
class Strategic a where
  -- | Apply two strategies in succession.
  (>->) :: a -> a -> a
  -- | Only apply the second strategy if the first one succeeds.
  (!->) :: a -> a -> a
  -- | Only apply the second strategy if the first one fails.
  (>-!) :: a -> a -> a

instance Strategic (Strat extra) where
  (>->) = Seq
  (!->) = OnChange
  (>-!) = OnNoChange

instance Strategic (Step extra) where
  (>->) = SeqS
  (!->) = OnChangeS
  (>-!) = OnNoChangeS

infixr 6 >-!->

-- | Apply two strategies in succession, with a @deepseq@ of the term in
-- between. Strategy layer only.
(>-!->) :: Strat extra -> Strat extra -> Strat extra
(>-!->) = DeepSeqS
