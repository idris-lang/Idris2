module Core.Erase

-- Erase 0-multiplicity arguments from runtime terms, or preserve them as dotted terms
-- Assumption: Terms are already type correct

import Core.Context
import Core.Context.Log
import Core.Env
import Core.TT

import Data.SnocList

import Libraries.Data.SnocList.SizeOf

data EraseMode = Erase | Dot

parameters {auto c : Ref Ctxt Defs}

  echeck : {vars : _} ->
           EraseMode -> RigCount -> Env Term vars -> Term vars -> Core (Term vars)

  echeckArg : {vars : _} ->
              EraseMode -> FC -> RigCount -> Env Term vars -> Term vars ->
              Core (Term vars)
  echeckArg mode fc rig env arg
      = if isErased rig
           then case mode of
                     Erase => pure $ Erased fc Placeholder
                     Dot => pure $ Erased fc (Dotted !(echeck mode rig env arg))
           else echeck mode rig env arg

  echeckAlt : {vars : _} ->
              EraseMode ->
              -- must be Rig0 or Rig1
              (rhsrig : RigCount) ->
              Env Term vars ->
              (scrig : RigCount) ->
              CaseAlt vars ->
              Core (CaseAlt vars)
  echeckAlt mode rig env scrig (ConCase fc n t sc)
      = pure $ ConCase fc n t !(echeckScope env sc)
    where
      echeckScope : {vars : _} -> Env Term vars -> CaseScope vars ->
                    Core (CaseScope vars)
      echeckScope env (RHS _ tm) = pure $ RHS [] !(echeck mode rig env tm)
      echeckScope env (Arg c x sc)
            -- We don't have the type of the argument, but the good news is
            -- that we don't need it because we only need multiplicities and
            -- they are cached in App nodes.
          = do let env'
                   = env :<
                     PVar fc (rigMult scrig c) Explicit (Erased fc Placeholder)
               sc' <- echeckScope env' sc
               pure (Arg c x sc')
  echeckAlt mode rig env scrig (DelayCase fc t a rhs)
      = do -- See above for why the types are erased
           let env'
               = env :<
                 PVar fc erased Implicit (Erased fc Placeholder) :<
                 PVar fc scrig Explicit (Erased fc Placeholder)
           rhs' <- echeck mode rig env' rhs
           pure (DelayCase fc t a rhs')
  echeckAlt mode rig env scrig (ConstCase fc c rhs)
      = pure $ ConstCase fc c !(echeck mode rig env rhs)
  echeckAlt mode rig env scrig (DefaultCase fc rhs)
      = pure $ DefaultCase fc !(echeck mode rig env rhs)

  echeckAlts : {vars : _} ->
               EraseMode ->
               (rhsrig : RigCount) ->
               Env Term vars ->
               (scrig : RigCount) ->
               List (CaseAlt vars) ->
               Core (List (CaseAlt vars))
  echeckAlts mode rig env scrig [] = pure []
  echeckAlts mode rig env scrig (a :: alts)
     = do a' <- echeckAlt mode rig env scrig a
          alts' <- echeckAlts mode rig env scrig alts
          pure (a' :: alts')

  echeckBinder : {vars : _} ->
                 EraseMode -> RigCount -> Env Term vars -> Binder (Term vars) ->
                 Core (Binder (Term vars))
  echeckBinder mode rig env (Lam fc c p ty) = pure $ Lam fc c p ty
  echeckBinder mode rig env (Let fc c val ty)
      = do val' <- echeck mode (rigMult rig c) env val
           pure (Let fc c val' ty)
  echeckBinder mode rig env (Pi fc c p ty)
      = do ty' <- echeck mode (rigMult rig c) env ty
           pure (Pi fc c p ty')
  echeckBinder mode rig env (PVar fc c p ty)
      = pure (PVar fc c p ty)
  echeckBinder mode rig env (PLet fc c val ty)
      = do val' <- echeck mode (rigMult rig c) env val
           pure (PLet fc c val' ty)
  echeckBinder mode rig env (PVTy fc c ty)
      = pure (PVTy fc c ty)

  substMeta : {drop, vars : _} ->
              Term (Scope.addInner vars drop) -> List (Term vars) ->
              SizeOf drop -> SubstEnv drop vars ->
              Core (Term vars)
  substMeta (Bind bfc n (Lam _ c e ty) sc) (a :: as) drop env
      = substMeta sc as (suc drop) (Subst.bind {tm = Term} env a)
  substMeta (Bind bfc n (Let _ c val ty) sc) as drop env
      = substMeta (subst val sc) as drop env
  substMeta rhs [] drop env = pure (substs drop env rhs)
  substMeta rhs _ _ _
      = throw (InternalError "Badly formed metavar solution")

  expandMeta : {vars : _} ->
               EraseMode -> RigCount -> Env Term vars ->
               Name -> Int -> Def -> List (RigCount, Term vars) ->
               Core (Term vars)
  expandMeta mode rig env n idx (Function _ fn _ _) args
      = do tm <- substMeta (embed fn) (map snd args) zero (Subst.empty {tm = Term})
           echeck mode rig env tm
  expandMeta mode rig env n idx def _
      = throw (InternalError ("Badly formed metavar solution " ++ show n ++ " " ++ show def))

  echeck mode rig env (Meta fc n i args)
      = do defs <- get Ctxt
           Just gdef <- lookupCtxtExact (Resolved i) (gamma defs)
                | _ => undefinedName fc n
           let expand = branchZero
                          (case type gdef of
                                Erased {} => True
                                _ => False)
                          (case definition gdef of
                                Function {} => True
                                _ => False)
                          rig
           if expand
              then expandMeta mode rig env n i (definition gdef) args
              else do args' <- traverse (\ (c, arg) => do
                                   let argRig = rigMult rig c
                                   arg' <- echeckArg mode fc argRig env arg
                                   pure (c, arg')) args
                      pure (Meta fc n i args')
  echeck mode rig_in env (Bind fc nm b sc)
      = do b' <- echeckBinder mode rig env b

           -- Anything linear can't be used in the scope of a let/lambda, if
           -- we're checking in general context
           let (env', rig') = case b of
                                   Pi _ _ _ _ => (env, rig)
                                   _ => (restrictEnv env rig, presence rig)

           sc' <- echeck mode rig' (env' :< b) sc
           pure (Bind fc nm b' sc')
    where
      rig : RigCount
      rig = case b of
                 Pi _ _ _ _ =>
                      if isErased rig_in
                         then erased
                         else top -- checking as if an inspectable run-time type
                 _ => rig_in
  echeck mode rig env (App fc fn q arg)
      = do fn' <- echeck mode rig env fn
           let argRig = rigMult rig q
           arg' <- echeckArg mode fc argRig env arg
           pure (App fc fn' q arg')
  echeck mode rig env (As fc s var pat)
      = pure (As fc s !(echeck mode rig env var) !(echeck mode rig env pat))
  echeck mode rig env (Case fc ct scrig sc ty alts)
      = do sc' <- echeck mode (rigMult scrig rig) env sc
           alts' <- echeckAlts mode (presence rig) (restrictEnv env rig) scrig alts
           pure (Case fc ct scrig sc' ty alts')
  echeck mode rig env (TDelay fc r ty arg)
      = pure (TDelay fc r ty !(echeck mode rig env arg))
  echeck mode rig env (TForce fc r tm) = pure (TForce fc r !(echeck mode rig env tm))
  echeck mode rig env (Erased fc (Dotted t))
     = pure (Erased fc (Dotted !(echeck mode rig env t)))
  echeck mode rig env tm = pure tm

  export
  erase : {vars : _} ->
          RigCount -> Env Term vars -> Term vars -> Core (Term vars)
  erase = echeck Erase

  export
  dot : {vars : _} ->
        RigCount -> Env Term vars -> Term vars -> Core (Term vars)
  dot = echeck Dot
