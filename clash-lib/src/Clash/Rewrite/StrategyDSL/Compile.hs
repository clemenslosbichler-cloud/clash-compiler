{-|
  Copyright  :  (C) 2026, QBayLogic B.V.
  License    :  BSD2 (see the file LICENSE)
  Maintainer :  QBayLogic B.V. <devops@qbaylogic.com>

  Compile a "Clash.Rewrite.StrategyDSL" strategy into executable dispatch
  code, at runtime. 'compile' produces the fused fast path: one constructor
  match per node drives both the dispatch of the node program and the
  descent into the node's children.
-}

{-# LANGUAGE DisambiguateRecordFields #-}
{-# LANGUAGE DuplicateRecordFields #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE NoFieldSelectors #-}
{-# LANGUAGE OverloadedRecordDot #-}

module Clash.Rewrite.StrategyDSL.Compile
  ( compile
  , compileReference
  , dispatch
  , asRewrite
  , validateStrat
  ) where

import Data.List (tails)
import Data.Maybe (isJust)

import Clash.Core.Term
  (Bind (..), CoreContext (..), Term (..), bindToList, patIds, primArg)
import Clash.Core.VarEnv (extendInScopeSet, extendInScopeSetList)
import Clash.Rewrite.StrategyDSL
import Clash.Rewrite.Types (Rewrite, RewriteMonad, TransformContext (..))
import Clash.Rewrite.Util (apply, applyWith)

import qualified Clash.Rewrite.Combinators as Comb
import qualified Control.Monad.Writer as Writer
import qualified Data.Monoid as Monoid

-- | A compiled 'Step': the node program per 'Term' constructor. 'Nothing'
-- means the program is the identity at that constructor, which lets the
-- traversals skip the change-listening machinery there entirely.
data FusedTransformation extra = FusedTransformation
  { var     :: !(Maybe (Rewrite extra))
  , data_   :: !(Maybe (Rewrite extra))
  , literal :: !(Maybe (Rewrite extra))
  , prim    :: !(Maybe (Rewrite extra))
  , lam     :: !(Maybe (Rewrite extra))
  , tyLam   :: !(Maybe (Rewrite extra))
  , app     :: !(Maybe (Rewrite extra))
  , tyApp   :: !(Maybe (Rewrite extra))
  , let_    :: !(Maybe (Rewrite extra))
  , case_   :: !(Maybe (Rewrite extra))
  , cast    :: !(Maybe (Rewrite extra))
  , tick    :: !(Maybe (Rewrite extra))
  }

mkProg :: (Constructor -> Maybe (Rewrite extra)) -> FusedTransformation extra
mkProg f = FusedTransformation
  { var     = f CVar
  , data_   = f CData
  , literal = f CLiteral
  , prim    = f CPrim
  , lam     = f CLam
  , tyLam   = f CTyLam
  , app     = f CApp
  , tyApp   = f CTyApp
  , let_    = f CLet
  , case_   = f CCase
  , cast    = f CCast
  , tick    = f CTick
  }

-- | The table's program at a constructor; strategy-construction time only.
progAt :: FusedTransformation extra -> Constructor -> Maybe (Rewrite extra)
progAt prog con = case con of
  CVar     -> prog.var
  CData    -> prog.data_
  CLiteral -> prog.literal
  CPrim    -> prog.prim
  CLam     -> prog.lam
  CTyLam   -> prog.tyLam
  CApp     -> prog.app
  CTyApp   -> prog.tyApp
  CLet     -> prog.let_
  CCase    -> prog.case_
  CCast    -> prog.cast
  CTick    -> prog.tick

-- | The table's program for a node's constructor; the per-node lookup.
{-# INLINE progFor #-}
progFor :: FusedTransformation extra -> Term -> Maybe (Rewrite extra)
progFor prog tm = case tm of
  Var{}     -> prog.var
  Data{}    -> prog.data_
  Literal{} -> prog.literal
  Prim{}    -> prog.prim
  Lam{}     -> prog.lam
  TyLam{}   -> prog.tyLam
  App{}     -> prog.app
  TyApp{}   -> prog.tyApp
  Let{}     -> prog.let_
  Case{}    -> prog.case_
  Cast{}    -> prog.cast
  Tick{}    -> prog.tick

-- | Run a program table on a term of unknown constructor.
progDispatch :: FusedTransformation extra -> Rewrite extra
progDispatch prog = \ctx tm -> case progFor prog tm of
  Nothing -> pure tm
  Just p  -> p ctx tm

-- | An worker's invocation on a node: match the worker, extract the node's
-- fields, call the worker. INLINE is load-bearing at the 'mkBucket' call
-- site: it compiles the worker dispatch and field extraction into the bucket
-- closure's own body, so a member attempt crosses only the worker's closure
-- boundary — ticky showed the intermediate wrapper closure at ~160 bytes
-- per attempt across ~157M attempts on wireDemoTest.
applyWorker
  :: TransformationWorker extra
  -> TransformContext -> Term -> RewriteMonad extra Term
applyWorker worker ctx tm = case worker of
  OnVar f -> case tm of
    Var i -> f ctx tm i
    _ -> pure tm
  OnData f -> case tm of
    Data dc -> f ctx tm dc
    _ -> pure tm
  OnLiteral f -> case tm of
    Literal l -> f ctx tm l
    _ -> pure tm
  OnPrim f -> case tm of
    Prim p -> f ctx tm p
    _ -> pure tm
  OnLam f -> case tm of
    Lam v e -> f ctx tm v e
    _ -> pure tm
  OnTyLam f -> case tm of
    TyLam tv e -> f ctx tm tv e
    _ -> pure tm
  OnApp f -> case tm of
    App fun arg -> f ctx tm fun arg
    _ -> pure tm
  OnTyApp f -> case tm of
    TyApp fun argTy -> f ctx tm fun argTy
    _ -> pure tm
  OnLet f -> case tm of
    Let bnd body -> f ctx tm bnd body
    _ -> pure tm
  OnCase f -> case tm of
    Case subj altsTy alts -> f ctx tm subj altsTy alts
    _ -> pure tm
  OnCast f -> case tm of
    Cast e fromTy toTy -> f ctx tm e fromTy toTy
    _ -> pure tm
  OnTick f -> case tm of
    Tick tick e -> f ctx tm tick e
    _ -> pure tm
  Worker _ r -> r ctx tm
  AnyWorker r -> r ctx tm
{-# INLINE applyWorker #-}

-- | The worker a transformation registers at a constructor, if any.
workerAt
  :: Constructor
  -> [TransformationWorker extra] -> Maybe (TransformationWorker extra)
workerAt con = go
 where
  go [] = Nothing
  go (worker : rest) = case workerConstructor worker of
    Just con'
      | con' == con -> Just worker
      | otherwise -> go rest
    Nothing -> Just worker

-- | A transformation's worker table as a program table: its worker at every
-- constructor it registers for, uninstrumented.
transformationProg :: Transformation extra -> FusedTransformation extra
transformationProg transformation =
  mkProg (\con -> applyWorker <$> workerAt con transformation.workers)

-- | A transformation as a plain uninstrumented rewrite: match the term
-- against the worker table, run the worker on a match, return the term
-- untouched otherwise. Use where a transformation is invoked from inside
-- another transformation (any instrumentation is the caller's); bind the
-- result once rather than rebuilding it per call.
asRewrite :: Transformation extra -> Rewrite extra
asRewrite spec = progDispatch (transformationProg spec)

-- | One member's guard: match the term against the member's full worker
-- table; run the member instrumented on a match, return the term untouched
-- (without instrumentation) otherwise.
memberGuard :: String -> FusedTransformation extra -> Rewrite extra
memberGuard name table = \ctx tm -> case progFor table tm of
  Nothing -> pure tm
  Just invoke -> fst <$> applyWith name ctx tm (invoke ctx tm)

-- | The chain-level validation shared by 'compile' (as an error) and
-- 'validateStrat' (as a result).
chainError :: [Transformation extra] -> Maybe String
chainError members
  | null members
  = Just "empty chain"
  | name : _ <- [n | n : rest <- tails (map (.name) members), n `elem` rest]
  = Just ("duplicate transformation name in one chain: " <> show name
          <> " (alias one occurrence with 'named')")
  | otherwise
  = Nothing

validateChainMembers :: [Transformation extra] -> [Transformation extra]
validateChainMembers members = case chainError members of
  Just err -> error ("Clash.Rewrite.StrategyDSL.Compile: " <> err)
  Nothing -> members

-- | Compile a chain to its per-constructor buckets.
compileChain :: [Transformation extra] -> FusedTransformation extra
compileChain members0 = mkProg bucketProg
 where
  members = validateChainMembers members0
  annotated =
    [ (m.name, m.workers, memberGuard m.name (transformationProg m))
    | m <- members
    ]

  bucketProg con = case bucketAt con of
    [] -> Nothing
    bucket -> Just (mkBucket bucket)

  -- The constructor's bucket: each member's worker at this constructor, paired with
  -- the composed guards of the bucket members after it (the member's
  -- guarded suffix).
  bucketAt con =
    [ (name, worker, composeGuards [g | (_, es', g) <- rest, isJust (workerAt con es')])
    | (name, es, _guard) : rest <- tails annotated
    , Just worker <- [workerAt con es]
    ]

-- | A bucket: run the members in order on the node; after the first change,
-- hand the term to the member's guarded suffix.
mkBucket
  :: [(String, TransformationWorker extra, Rewrite extra)] -> Rewrite extra
mkBucket [] = \_ctx tm -> pure tm
mkBucket ((name, worker, suffix) : rest) =
  let restK = case rest of
        [] -> Nothing
        _ -> Just (mkBucket rest)
  in \ctx tm -> do
       (t, changedFlag) <- applyWith name ctx tm (applyWorker worker ctx tm)
       if changedFlag
         then suffix ctx t
         else case restK of
           Nothing -> pure t
           Just k -> k ctx t

-- | @g1 ctx t >>= g2 ctx >>= …@: offer the term to each remaining bucket
-- member through its full worker table.
composeGuards :: [Rewrite extra] -> Rewrite extra
composeGuards [] = \_ctx tm -> pure tm
composeGuards (g0 : gs0) = go g0 gs0
 where
  go g [] = g
  go g (g' : gs) = let k = go g' gs in \ctx tm -> g ctx tm >>= k ctx

compileStep :: Step extra -> FusedTransformation extra
compileStep step = case step of
  Chain members -> compileChain members

  SeqS a b ->
    let pa = compileStep a
        pb = compileStep b
        dispatchB = progDispatch pb
    in mkProg $ \con -> case (progAt pa con, progAt pb con) of
         (Nothing, kb) -> kb
         (Just ka, Nothing) -> Just $ \ctx tm -> do
           (t, w) <- Writer.listen (ka ctx tm)
           if Monoid.getAny w then dispatchB ctx t else pure t
         (Just ka, Just kb) -> Just $ \ctx tm -> do
           (t, w) <- Writer.listen (ka ctx tm)
           -- When the left side did not signal change the term is untouched,
           -- so the right side's program for this same constructor still
           -- applies.
           if Monoid.getAny w then dispatchB ctx t else kb ctx t

  OnChangeS a b ->
    let pa = compileStep a
        dispatchB = progDispatch (compileStep b)
    in mkProg $ \con -> case progAt pa con of
         Nothing -> Nothing
         Just ka -> Just $ \ctx tm -> do
           (t, w) <- Writer.listen (ka ctx tm)
           if Monoid.getAny w then dispatchB ctx t else pure t

  OnNoChangeS a b ->
    let pa = compileStep a
        pb = compileStep b
    in mkProg $ \con -> case (progAt pa con, progAt pb con) of
         (Nothing, kb) -> kb
         (Just ka, Nothing) -> Just ka
         (Just ka, Just kb) -> Just $ \ctx tm -> do
           (t, w) <- Writer.listen (ka ctx tm)
           if Monoid.getAny w then pure t else kb ctx t

  EmbedS strat ->
    let embedded = compile strat
    in mkProg (\_con -> Just embedded)

-- | A node program as a plain rewrite: match the constructor once and run
-- that constructor's program, without traversing. For composing a 'Step'
-- with plain combinators, and for testing chains in isolation.
dispatch :: Step extra -> Rewrite extra
dispatch step = progDispatch (compileStep step)

{-
Note [NonRec erasure during descent]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'Clash.Rewrite.Combinators.allR' matches let-expressions through the 'Letrec'
pattern synonym and rebuilds them with 'Rec' bindings, so any 'NonRec' let a
traversal descends into comes back as a 'Rec' let. 'descend' replicates that
behavior deliberately: preserving 'NonRec' is a real behavior change
(downstream code branches on 'Rec'/'NonRec', and netlist rendering order can
shift) that must be validated on its own, separately from this dispatch
machinery.
-}

-- | The one-level descent, replicating 'Clash.Rewrite.Combinators.allR'
-- exactly: same 'CoreContext' pushes, same 'InScopeSet' extensions, and the
-- argument's context computed from the already-rewritten function. A copy
-- rather than a call because 'allR' is polymorphic in its monad (it is also
-- used at 'Control.Monad.State.StateT' transformer stacks) while the hot
-- traversals want the statically known 'RewriteMonad' bind.
--
-- INLINE is load-bearing: 'descend' is not self-recursive (it recurses
-- through its @go@ argument), and inlining it into each fused traversal's
-- local @go@ lets GHC's worker\/wrapper pass the 'TransformContext' fields
-- unboxed around the whole traversal loop, as the members' strictness
-- signatures demand. Left out-of-line, every child visit allocates a fresh
-- 'TransformContext' just to hand it to the unknown @go@ — measured as ~11%
-- extra total allocation on wireDemoTest.
{-# INLINE descend #-}
descend :: Rewrite extra -> Rewrite extra
descend go (TransformContext is c) tm = case tm of
  Lam v e ->
    Lam v <$> go (TransformContext (extendInScopeSet is v) (LamBody v : c)) e

  TyLam tv e ->
    TyLam tv <$> go (TransformContext (extendInScopeSet is tv) (TyLamBody tv : c)) e

  App fun arg -> do
    fun' <- go (TransformContext is (AppFun : c)) fun
    -- The argument's context is computed from the already rewritten
    -- function; the order is load-bearing.
    arg' <- go (TransformContext is (AppArg (primArg fun') : c)) arg
    pure (App fun' arg')

  TyApp fun argTy ->
    (`TyApp` argTy) <$> go (TransformContext is (TyAppC : c)) fun

  -- See Note [NonRec erasure during descent]
  Let bnd body -> do
    let bs = bindToList bnd
        bndrs = map fst bs
        is' = extendInScopeSetList is bndrs
    bs' <- traverse
             (\(b, rhs) -> (,) b <$> go (TransformContext is' (LetBinding b bndrs : c)) rhs)
             bs
    body' <- go (TransformContext is' (LetBody bs : c)) body
    pure (Let (Rec bs') body')

  Case subj altsTy alts -> do
    subj' <- go (TransformContext is (CaseScrut : c)) subj
    alts' <- traverse
               (\(p, e) ->
                  let (tvs, ids) = patIds p
                      isAlt = extendInScopeSetList (extendInScopeSetList is tvs) ids
                  in (,) p <$> go (TransformContext isAlt (CaseAlt p : c)) e)
               alts
    pure (Case subj' altsTy alts')

  Cast e fromTy toTy ->
    (\e' -> Cast e' fromTy toTy) <$> go (TransformContext is (CastBody : c)) e

  Tick tick e ->
    Tick tick <$> go (TransformContext is (TickC tick : c)) e

  -- Var, Data, Literal, Prim: no subterms.
  _ -> pure tm

-- The recursion structure of each traversal is pinned to its
-- "Clash.Rewrite.Combinators" counterpart, with the node program as @r@; a
-- constructor without a program skips the change-listening machinery and goes
-- straight to the descent (or the leaf return).

-- | 'Comb.topdownR': repeat the program at each node until it no longer
-- fires, then descend. See Note [topdown repeatR] in
-- "Clash.Rewrite.Combinators".
fusedTopDown :: FusedTransformation extra -> Rewrite extra
fusedTopDown prog = go
 where
  go ctx tm = case progFor prog tm of
    Nothing -> descend go ctx tm
    Just p -> do
      (t, w) <- Writer.listen (p ctx tm)
      if Monoid.getAny w then go ctx t else descend go ctx tm

-- | 'Comb.topdownSucR': run the program once; when it fired, stop — neither
-- repeating nor descending below it.
fusedTopDownSuc :: FusedTransformation extra -> Rewrite extra
fusedTopDownSuc prog = go
 where
  go ctx tm = case progFor prog tm of
    Nothing -> descend go ctx tm
    Just p -> do
      (t, w) <- Writer.listen (p ctx tm)
      if Monoid.getAny w then pure t else descend go ctx tm

-- | 'Comb.bottomupR': descend first, run the program once on the rebuilt
-- node.
fusedBottomUp :: FusedTransformation extra -> Rewrite extra
fusedBottomUp prog = go
 where
  go ctx tm = do
    tm' <- descend go ctx tm
    case progFor prog tm' of
      Nothing -> pure tm'
      Just p -> p ctx tm'

-- | 'Comb.innerMost': bottom-up; when the program fires, re-traverse the
-- result until the innermost fixpoint is reached.
fusedInnerMost :: FusedTransformation extra -> Rewrite extra
fusedInnerMost prog = go
 where
  go ctx tm = do
    tm' <- descend go ctx tm
    case progFor prog tm' of
      Nothing -> pure tm'
      Just p -> do
        (t, w) <- Writer.listen (p ctx tm')
        if Monoid.getAny w then go ctx t else pure t

-- | 'Comb.topdownFixR': a 'settle' loop (@'Comb.repeatR' r@) plus the
-- tryParent\/childChanged\/parentChanged loop from Note [topdownFixR] in
-- "Clash.Rewrite.Combinators".
fusedTopDownFix :: FusedTransformation extra -> Rewrite extra
fusedTopDownFix prog = goFix True
 where
  settle ctx tm = case progFor prog tm of
    Nothing -> pure tm
    Just p -> do
      (t, w) <- Writer.listen (p ctx tm)
      if Monoid.getAny w then settle ctx t else pure t

  goFix tryParent ctx tm = do
    t1 <- if tryParent then settle ctx tm else pure tm
    (t2, childChanged) <- Writer.listen (descend (goFix True) ctx t1)
    if Monoid.getAny childChanged
      then do
        (t3, parentChanged) <- Writer.listen (settle ctx t2)
        if Monoid.getAny parentChanged
          then goFix False ctx t3
          else pure t3
      else pure t2

-- | Compile a strategy into its fused dispatch code. Compilation happens
-- when the result is built, not when it runs.
compile :: Strat extra -> Rewrite extra
compile strat = case strat of
  Seq a b -> compile a Comb.>-> compile b
  DeepSeqS a b -> compile a Comb.>-!-> compile b
  OnChange a b -> compile a Comb.!-> compile b
  OnNoChange a b -> compile a Comb.>-! compile b
  Repeat a -> Comb.repeatR (compile a)
  Pass name rewrite -> apply name rewrite
  CallStrategy rewrite -> rewrite
  TopDown step -> fusedTopDown (compileStep step)
  BottomUp step -> fusedBottomUp (compileStep step)
  TopDownFix step -> fusedTopDownFix (compileStep step)
  TopDownSuc step -> fusedTopDownSuc (compileStep step)
  InnerMost step -> fusedInnerMost (compileStep step)

-- | Compile a strategy into its unfused reference: the same node programs,
-- run through the "Clash.Rewrite.Combinators" traversals. Agrees with
-- 'compile' on results, transformation counts, and change flags.
compileReference :: Strat extra -> Rewrite extra
compileReference = goStrat
 where
  goStrat strat = case strat of
    Seq a b -> goStrat a Comb.>-> goStrat b
    DeepSeqS a b -> goStrat a Comb.>-!-> goStrat b
    OnChange a b -> goStrat a Comb.!-> goStrat b
    OnNoChange a b -> goStrat a Comb.>-! goStrat b
    Repeat a -> Comb.repeatR (goStrat a)
    Pass name rewrite -> apply name rewrite
    CallStrategy rewrite -> rewrite
    TopDown step -> Comb.topdownR (goStep step)
    BottomUp step -> Comb.bottomupR (goStep step)
    TopDownFix step -> Comb.topdownFixR (goStep step)
    TopDownSuc step -> Comb.topdownSucR (goStep step)
    InnerMost step -> Comb.innerMost (goStep step)

  goStep step = case step of
    SeqS a b -> goStep a Comb.>-> goStep b
    OnChangeS a b -> goStep a Comb.!-> goStep b
    OnNoChangeS a b -> goStep a Comb.>-! goStep b
    EmbedS strat -> goStrat strat
    Chain members0 ->
      -- Per constructor, the sequential apply chain over that constructor's
      -- bucket, each member guarded on its full worker table.
      let members = validateChainMembers members0
          applied = [(m, apply m.name (asRewrite m)) | m <- members]
          table = mkProg $ \con ->
            case [r | (m, r) <- applied, isJust (workerAt con m.workers)] of
              [] -> Nothing
              bucket -> Just (foldr1 (Comb.>->) bucket)
      in progDispatch table

-- | Check the properties 'compile' would otherwise fail on while building
-- the closure tree: chain-level rules ('chainError') for every chain in the
-- strategy. TransformationWorker-table rules are checked by
-- 'Clash.Rewrite.StrategyDSL.transform' when a spec is forced, which this
-- walk also does. Strategy specs should be covered by a unit test calling
-- this, restoring the build-time validation that Template Haskell
-- compilation used to provide.
validateStrat :: Strat extra -> Either String ()
validateStrat = goStrat
 where
  goStrat strat = case strat of
    Seq a b -> goStrat a >> goStrat b
    DeepSeqS a b -> goStrat a >> goStrat b
    OnChange a b -> goStrat a >> goStrat b
    OnNoChange a b -> goStrat a >> goStrat b
    Repeat a -> goStrat a
    Pass name _ -> name `seq` Right ()
    CallStrategy _ -> Right ()
    TopDown step -> goStep step
    BottomUp step -> goStep step
    TopDownFix step -> goStep step
    TopDownSuc step -> goStep step
    InnerMost step -> goStep step

  goStep step = case step of
    Chain members -> case chainError members of
      Just err -> Left err
      Nothing ->
        -- Force every member's worker table, surfacing 'toTransformation' errors.
        foldr (\m rest -> length m.workers `seq` rest) (Right ()) members
    SeqS a b -> goStep a >> goStep b
    OnChangeS a b -> goStep a >> goStep b
    OnNoChangeS a b -> goStep a >> goStep b
    EmbedS strat -> goStrat strat
