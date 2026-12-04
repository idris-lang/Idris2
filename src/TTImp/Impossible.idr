module TTImp.Impossible

import Core.Env
import Core.Metadata
import Core.TT
import Core.Value
import Core.UnifyState

import TTImp.TTImp
import TTImp.TTImp.Functor
import TTImp.Elab
import TTImp.Elab.App
import TTImp.Elab.Check

import Idris.REPL.Opts
import Idris.Syntax
import Idris.Resugar

import Data.DPair
import Libraries.Data.List.SizeOf

%default covering

-- This file contains support for building a guess at the term on the LHS of an
-- 'impossible' case, in order to help build a tree of covered cases for
-- coverage checking. Since the LHS by definition won't be well typed, we are
-- only guessing! But we can still do some type-directed disambiguation of
-- names.
-- Constants (fromInteger/fromString etc) won't be supported, because in general
-- they involve resolving interfaces - they'll just become unmatchable patterns.

match : {auto c : Ref Ctxt Defs} ->
        {vars : _} ->
        Env Term vars -> NF vars -> (Name, Int, Term vars) -> Core Bool
match env nty (n, i, rty)
    = do defs <- get Ctxt
         rtynf <- nf defs env rty
         sameRet nty rtynf
  where
    sameRet : NF vars -> NF vars -> Core Bool
    sameRet _ (NApp {}) = pure True
    sameRet _ (NErased {}) = pure True
    sameRet (NApp {}) _ = pure True
    sameRet (NErased {}) _ = pure True
    sameRet (NTCon _ n _ _) (NTCon _ n' _ _) = pure (n == n')
    sameRet (NPrimVal _ c) (NPrimVal _ c') = pure (c == c')
    sameRet (NType {}) (NType {}) = pure True
    sameRet nf (NBind fc _ (Pi {}) sc)
        = do defs <- get Ctxt
             sc' <- sc defs (toClosure defaultOpts env (Erased fc Placeholder))
             sameRet nf sc'
    sameRet _ _ = pure False

dropNoMatch : {auto c : Ref Ctxt Defs} ->
              {vars : _} ->
              Env Term vars -> Maybe (NF vars) -> List (Name, Int, GlobalDef) ->
              Core (List (Name, Int, GlobalDef))
dropNoMatch _ Nothing ts = pure ts
dropNoMatch env (Just nty) ts
    = -- if the return type of a thing in ts doesn't match nty, drop it
      filterM (match env nty . map (map $ embed . type)) ts

nextVar : {auto q : Ref QVar Int} ->
          FC -> Core (Term vars)
nextVar fc
    = do i <- get QVar
         put QVar (i + 1)
         pure (Ref fc Bound (MN "imp" i))

badClause : {auto c : Ref Ctxt Defs} ->
            {vars : _} ->
            Term vars ->
            List (WithFC RawImp) ->
            List (WithFC RawImp) ->
            List (Name, WithFC RawImp) ->
            Core a
badClause fn exps autos named
   = throw (GenericMsg (getLoc fn)
            ("Badly formed impossible clause "
               ++ show (!(toFullNames fn),
                        (.val) <$> exps,
                        (.val) <$> autos,
                        mapSnd (.val) <$> named)))

expandNest : NestedNames vars -> Name -> Maybe (Name, Nat)
expandNest nest n
      -- TODO: remove `the` after fix idris-lang/Idris2#3418
    = flip map (lookup n (names nest)) $ the (_ -> _) $ \(mn, args, _) =>
                  (fromMaybe n mn, length args)

skipArgs : {auto c : Ref Ctxt Defs} ->
           {auto q : Ref QVar Int} ->
           {vars : _} ->
           Env Term vars ->
           Nat -> Term vars -> NF vars -> Core (Term vars, NF vars)
skipArgs _ Z fn ty = pure (fn, ty)
skipArgs env (S n) fn (NBind _ _ (Pi {}) sc)
    = do let fc = getLoc fn
         e' <- nextVar fc
         defs <- get Ctxt
         skipArgs env n (App fc fn e') !(sc defs (toClosure defaultOpts env e'))
skipArgs _ (S n) fn ty
    = throw $ InternalError "Impossible happened: expected Pi-type, but got \{show ty}"

collectPatternVars : {auto q : Ref QVar Int} ->
                     Term (vars) ->
                     Core $ Exists (\dropped => (SizeOf dropped, SubstEnv dropped vars, Term (dropped ++ vars)))
collectPatternVars tm = go zero [] tm
  where
    go : SizeOf dropped -> SubstEnv dropped vars -> Term (dropped ++ vars) ->
         Core $ Exists (\dropped => (SizeOf dropped, SubstEnv dropped vars, Term (dropped ++ vars)))
    go sz sub tm@(Bind fc x b sc)
        = if isPatternBinder b
             then go (suc sz) (!(nextVar fc) :: sub) sc
             else pure $ Evidence _ (sz, sub, tm)
    go sz sub tm = pure $ Evidence _ (sz, sub, tm)

removePatternVars' : {auto q : Ref QVar Int} ->
                     Term vars -> Core (Term vars)
removePatternVars' tm
    = do Evidence _ (sz, sub, tm) <- collectPatternVars tm
         pure $ substs sz sub tm

export
removePatternVars : Term vars -> Core (Term vars)
removePatternVars tm
    = do q <- newRef QVar (the Int 0)
         removePatternVars' tm

parameters {auto c : Ref Ctxt Defs}
           {auto m : Ref MD Metadata}
           {auto u : Ref UST UState}
           {auto s : Ref Syn SyntaxInfo}
           {auto o : Ref ROpts REPLOpts}
           {vars : Scope}
           (env : Env Term vars)
           (nest : NestedNames vars)
  mutual
    processArgs : {auto q : Ref QVar Int} ->
                  Bool -> -- should be fully applied
                  Term vars -> NF vars ->
                  (expargs : List (WithFC RawImp)) ->
                  (autoargs : List (WithFC RawImp)) ->
                  (namedargs : List (Name, WithFC RawImp)) ->
                  Core (Term vars)
    -- unnamed takes priority
    processArgs con fn (NBind _ x (Pi _ _ Explicit ty) sc) (e :: exps) autos named
       = do e' <- mkTerm e.val (Just ty)
            defs <- get Ctxt
            processArgs con (App e.fc fn e')
                        !(sc defs (toClosure defaultOpts env e'))
                        exps autos named
    processArgs con fn (NBind _ x (Pi _ _ Explicit ty) sc) [] autos named
       = do defs <- get Ctxt
            case findNamed x named of
              Just ((_, e), named') =>
                 do e' <- mkTerm e.val (Just ty)
                    processArgs con (App e.fc fn e')
                                !(sc defs (toClosure defaultOpts env e'))
                                [] autos named'
              Nothing =>
                case findBindAllExpPattern named of
                  Just e => -- Found a bind-all pattern: {}
                    do e' <- mkTerm e.val (Just ty)
                       processArgs con (App e.fc fn e')
                                   !(sc defs (toClosure defaultOpts env e'))
                                   [] autos named
                  Nothing => -- Expected an explicit argument, but only implicits left
                         do let False = con
                              | True => throw $ GenericMsg (getLoc fn) $
                                                  "Cannot match on a partially applied constructor: "
                                                  ++ show !(toFullNames fn)
                            let True = null autos && null (filterBindAllExpPattern named)
                              | False => badClause fn [] autos named -- unexpected arguments
                            pure fn
    processArgs con fn (NBind _ x (Pi _ _ Implicit ty) sc) exps autos named
       = do defs <- get Ctxt
            case findNamed x named of
              Nothing => do let fc = getLoc fn
                            e' <- nextVar fc
                            processArgs con (App fc fn e')
                                        !(sc defs (toClosure defaultOpts env e'))
                                        exps autos named
              Just ((_, e), named') =>
                 do e' <- mkTerm e.val (Just ty)
                    processArgs con (App e.fc fn e')
                                !(sc defs (toClosure defaultOpts env e'))
                                exps autos named'
    processArgs con fn (NBind _ x (Pi _ _ AutoImplicit ty) sc) exps autos named
       = do defs <- get Ctxt
            case autos of
                 (e :: autos') => -- unnamed takes priority
                     do e' <- mkTerm e.val (Just ty)
                        processArgs con (App e.fc fn e')
                                    !(sc defs (toClosure defaultOpts env e'))
                                    exps autos' named
                 [] =>
                    case findNamed x named of
                       Nothing =>
                          do let fc = getLoc fn
                             e' <- nextVar fc
                             processArgs con (App fc fn e')
                                         !(sc defs (toClosure defaultOpts env e'))
                                         exps [] named
                       Just ((_, e), named') =>
                          do e' <- mkTerm e.val (Just ty)
                             processArgs con (App e.fc fn e')
                                         !(sc defs (toClosure defaultOpts env e'))
                                         exps [] named'
    processArgs _ fn _ (x :: _) autos named
       = throw $ GenericMsg x.fc "Too many arguments"
    processArgs _ fn _ exps autos named
       = if null exps && null autos && null (filterBindAllExpPattern named)
            then pure fn
            else badClause fn exps autos named

    buildApp : {auto q : Ref QVar Int} ->
               FC -> Name -> Maybe (Closure vars) ->
               (expargs : List (WithFC RawImp)) ->
               (autoargs : List (WithFC RawImp)) ->
               (namedargs : List (Name, WithFC RawImp)) ->
               Core (Term vars)
    buildApp fc n mty exps autos named
        = do defs <- get Ctxt

             let nestMapping = expandNest nest n
             let n = maybe n fst nestMapping

             gdefs <- lookupNameBy id n (gamma defs)
             mty' <- traverseOpt (evalClosure defs) mty

             [(n', i, gdef)] <- dropNoMatch env mty' gdefs
                | [] => if length gdefs == 0
                          then undefinedName fc n
                          else throw $ GenericMsg fc "\{show n} does not match expected type"
                | ts => throw $ AmbiguousName fc (map fst ts)

             let nestMapping = nestMapping <|> (getNameID n' (gamma defs) >>= expandNest nest . Resolved)
                            -- ^ Local block put raw name in `NestedNames` while parameters put `Resolved`.
                            --   So, we need to check both
             let skip = maybe 0 snd nestMapping

             tynf <- nf defs env $ embed $ type gdef
             -- #899 we need to make sure that type & data constructors are marked
             -- as such so that the coverage checker actually uses the matches in
             -- `impossible` branches to generate parts of the case tree.
             -- When `head` is `Func`, the pattern will be marked as forced and
             -- the coverage checker will considers that all the cases have been
             -- covered!
             let nameType = getDefNameType gdef
             let isCon = isJust (isCon nameType)
             (tm, ty) <- skipArgs env skip (Ref fc nameType (Resolved i)) tynf
             processArgs isCon tm ty exps autos named

    mkTerm : {auto q : Ref QVar Int} ->
             RawImp -> Maybe (Closure vars) ->
             Core (Term vars)
    mkTerm tm mty
        = do res <- case mty of
                      Nothing => pure Nothing
                      Just ty =>
                        handleUnify
                          (do defs <- get Ctxt
                              ty <- evalClosure defs ty
                              (tm', ty') <- elabTerm 0
                                                     (InLHS erased) [] nest env
                                                     (IBindHere (getFC tm) PATTERN tm)
                                                     (Just $ glueBack defs env ty)
                              log "declare.def.impossible" 10 "Elaborated \{show tm} using the expected type: \{show tm'}"
                              Just <$> removePatternVars' tm')
                          (\err => do
                              log "declare.def.impossible" 10 "Could not elaborate \{show tm} using the expected type; falling back to approximation"
                              log "declare.def.impossible" 10 $ "Error: \{show err}"
                              pure Nothing)
             maybe (go tm [] [] []) Core.pure res
      where
        go : RawImp ->
            (expargs : List (WithFC RawImp)) ->
            (autoargs : List (WithFC RawImp)) ->
            (namedargs : List (Name, WithFC RawImp)) ->
            Core (Term vars)
        go (IVar fc n) exps autos named
          = buildApp fc n mty exps autos named
        go (IAs fc fc' u n pat) exps autos named
          = go pat exps autos named
        go (IApp fc fn arg) exps autos named
          = go fn (MkFCVal fc arg :: exps) autos named
        go (IWithApp fc fn arg) exps autos named
          = go fn (MkFCVal fc arg :: exps) autos named
        go (IAutoApp fc fn arg) exps autos named
          = go fn exps (MkFCVal fc arg :: autos) named
        go (INamedApp fc fn nm arg) exps autos named
          = go fn exps autos ((nm, MkFCVal fc arg) :: named)
        go (IMustUnify fc r tm) exps autos named
          = Erased fc . Dotted <$> go tm exps autos named
        go (IPrimVal fc c) _ _ _
            = do let tm = PrimVal fc c
                 True <- isValidPrimType
                   | _ => throw $ GenericMsg fc "\{show tm} does not match expected type"
                 pure tm
          where
            isValidPrimType : Core Bool
            isValidPrimType
              = do defs <- get Ctxt
                   Just ty <- traverseOpt (evalClosure defs) mty
                     | _ => pure False
                   case (primType c, ty) of
                        (Nothing, NType {}) => pure True
                        (Just t1, NPrimVal _ (PrT t2)) => pure (t1 == t2)
                        _ => pure False
        go (IType fc) _ _ _
            = do defs <- get Ctxt
                 Just (NType {}) <- traverseOpt (evalClosure defs) mty
                   | _ => throw $ GenericMsg fc "Type does not match expected type"
                 pure (TType fc $ MN "top" 0)
        -- We're taking UniqueDefault here, _and_ we're falling through to error otherwise, which is sketchy.
        -- One option is to try each and emit an AmbiguousElab? We maybe should respect `UniqueDefault` if there
        -- is no evidence (mty), but we should _try_ to resolve here if there is an mty.
        go (IAlternative _ (UniqueDefault tm) _) exps autos named
          = go tm exps autos named
        go (Implicit fc _) _ _ _ = nextVar fc
        go (IBindVar fc _) _ _ _ = nextVar fc
        go tm _ _ _
          = do tm' <- pterm (map defaultKindedName tm) -- hack
               throw $ GenericMsg (getFC tm) "Unsupported term in impossible clause: \{show tm'}"

  -- Given an LHS that is declared 'impossible', build a term to match from,
  -- so that when we build the case tree for checking coverage, we take into
  -- account the impossible clauses
  export
  getImpossibleTerm : RawImp -> Core (Term vars)
  getImpossibleTerm tm
      = do q <- newRef QVar (the Int 0)
           mkTerm tm Nothing
