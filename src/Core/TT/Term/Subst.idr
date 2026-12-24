module Core.TT.Term.Subst

import Algebra
import Core.Name.Scoped

import Core.FC
import Core.TT.Binder
import Core.TT.Subst
import Core.TT.Term
import Core.TT.Var

import Data.Vect
import Data.SnocList.Quantifiers

import Libraries.Data.SnocList.SizeOf

%default total

public export
SubstEnv : Scope -> Scoped
SubstEnv = Subst Term

single : Term vars -> SubstEnv [<x] vars
single n = [<n]

findDropVar : Var (Scope.addInner outer dropped) ->
              SubstEnv dropped outer ->
              Maybe (Var outer)
findDropVar (MkVar var) [<] = Just (MkVar var)
findDropVar (MkVar First) (env :< tm) = Nothing
findDropVar (MkVar (Later p)) (env :< tm)
    = findDropVar (MkVar p) env

findVar : SizeOf inner ->
          Var (Scope.addInner (Scope.addInner outer dropped) inner) ->
          SubstEnv dropped outer ->
          Maybe (Var (Scope.addInner outer inner))
findVar inn var env = case sizedView inn of
  Z       => findDropVar var env
  S inn => case var of
    MkVar First     => Just (MkVar First)
    MkVar (Later p) => map weaken (findVar inn (MkVar p) env)

substTerm : Substitutable Term Term
substTerms : Substitutable Term (List . Term)
substVect : forall a. Substitutable Term (Vect a . Term)
substBinder : Substitutable Term (Binder . Term)
substTaggedTerms : forall a. Substitutable Term (List . (a,) . Term)
substAlt : Substitutable Term CaseAlt
substCaseScope : Substitutable Term CaseScope

substTerm drp inn env (Local fc r _ prf)
    = find (\ (MkVar p) => Local fc r _ p) drp inn (MkVar prf) env
substTerm drp inn env (Ref fc x name) = Ref fc x name
substTerm drp inn env (Meta fc n i xs)
    = Meta fc n i (substTaggedTerms drp inn env xs)
substTerm drp inn env (Bind fc x b scope)
    = Bind fc x (substBinder drp inn env b)
                (substTerm drp (suc inn) env scope)
substTerm drp inn env (App fc fn c arg)
    = App fc (substTerm drp inn env fn) c (substTerm drp inn env arg)
substTerm drp inn env (As fc s as pat)
    = As fc s (substTerm drp inn env as) (substTerm drp inn env pat)
substTerm drp inn env (Case fc t c sc scty alts)
    = Case fc t c (substTerm drp inn env sc)
                  (substTerm drp inn env scty)
                  (map (assert_total $ substAlt drp inn env) alts)
substTerm drp inn env (TDelayed fc x y) = TDelayed fc x (substTerm drp inn env y)
substTerm drp inn env (TDelay fc x t y)
    = TDelay fc x (substTerm drp inn env t) (substTerm drp inn env y)
substTerm drp inn env (TForce fc r x) = TForce fc r (substTerm drp inn env x)
substTerm drp inn env (PrimVal fc c) = PrimVal fc c
substTerm drp inn env (PrimOp fc x args)
    = PrimOp fc x (substVect drp inn env args)
substTerm drp inn env (Erased fc Impossible) = Erased fc Impossible
substTerm drp inn env (Erased fc Placeholder) = Erased fc Placeholder
substTerm drp inn env (Erased fc (Dotted t)) = Erased fc (Dotted (substTerm drp inn env t))
substTerm drp inn env (Unmatched fc u) = Unmatched fc u
substTerm drp inn env (TType fc u) = TType fc u

substTerms drp inn env xs
  = assert_total $ map (substTerm drp inn env) xs

substVect drp inn env xs
  = assert_total $ map (substTerm drp inn env) xs

substBinder drp inn env b
  = assert_total $ map (substTerm drp inn env) b

substTaggedTerms drp inn env b
  = assert_total $ map @{Compose} (substTerm drp inn env) b

substCaseScope drp inn env (RHS fs tm)
  = let (fs', tm') = applyForced fs (substTerm drp inn env tm)
    in RHS fs' tm'
  where
    applyForced : List (Var (Scope.addInner (Scope.addInner outer dropped) inner), Term (Scope.addInner (Scope.addInner outer dropped) inner)) ->
                  Term (Scope.addInner outer inner) ->
                  (List (Var (Scope.addInner outer inner), Term (Scope.addInner outer inner)), Term (Scope.addInner outer inner))
    applyForced [] body = ([], body)
    applyForced ((v, eq_tm) :: fs) body
        = case findVar inn v env of
              Just v' =>
                let (restFs, finalBody) = applyForced fs body
                in ((v', substTerm drp inn env eq_tm) :: restFs, finalBody)
              -- If we can not substitute in the vars, the equality should be kept into erased for further
              -- totality checker analysis
              Nothing =>
                let lhsTm = find (\(MkVar prf) => Local EmptyFC Nothing _ prf) drp inn v env
                in case lhsTm of
                  r@(Ref _ Bound _) =>
                              let rhsTm = substTerm drp inn env eq_tm
                                  bnd = Let EmptyFC erased (As EmptyFC UseRight r rhsTm) (Erased EmptyFC Placeholder)
                                  -- no need to pass actual binder variable name because it is not in use by rhs actually
                                  -- so UN Underscore is legit
                                  newBody = Bind EmptyFC (UN Underscore) bnd (weaken body)
                                  (restFs, finalBody) = applyForced fs newBody
                              in (restFs, finalBody)
                  _ => applyForced fs body

substCaseScope drp inn env (Arg c x sc) = Arg c x (substCaseScope drp (suc inn) env sc)

substAlt drp inn env (ConCase fc n t sc) = ConCase fc n t (substCaseScope drp inn env sc)
substAlt drp inn env (DelayCase fc ty arg sc) = DelayCase fc ty arg (substTerm drp (suc (suc inn)) env sc)
substAlt drp inn env (ConstCase fc c sc) = ConstCase fc c (substTerm drp inn env sc)
substAlt drp inn env (DefaultCase fc sc) = DefaultCase fc (substTerm drp inn env sc)

export
substs : SizeOf dropped -> SubstEnv dropped vars -> Term (Scope.addInner vars dropped) -> Term vars
substs dropped env tm = substTerm dropped zero env tm

export
subst : Term vars -> Term (Scope.bind vars x) -> Term vars
subst val tm = substs (suc zero) (Subst.single val) tm

public export
substMeta : {vars : _} -> Term vars -> List (Term vars) ->
                  Maybe (Term vars)
substMeta tm args = go tm args zero (Subst.empty {tm = Term})
  where
    go : {drop, vars : _} ->
         Term (Scope.addInner vars drop) -> List (Term vars) ->
         SizeOf drop -> SubstEnv drop vars ->
         Maybe (Term vars)
    go (Bind _ _ (Lam {}) sc) (a :: as) drop env
        = go sc as (suc drop) (Subst.bind {tm = Term} env a)
    go (Bind _ _ (Let _ _ val _) sc) as drop env
        = assert_total $ go (subst val sc) as drop env
    go rhs [] drop env = Just (substs drop env rhs)
    go _ _ _ _ = Nothing
