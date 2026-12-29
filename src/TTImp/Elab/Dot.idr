module TTImp.Elab.Dot

import Core.Env
import Core.Metadata
import Core.UnifyState

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.TTImp

%default covering

export
registerDot : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              RigCount -> Env Term vars ->
              FC -> DotReason ->
              Term vars -> Glued vars ->
              Core (Term vars, Glued vars)
registerDot rig env fc reason wantedTm gexpty
    = do nm <- genName "dotTm"
         expty <- getTerm gexpty
         metaval <- metaVar fc rig env nm expty
         addDot fc env nm wantedTm reason metaval
         let tm = case reason of
                    UserDotted => Erased fc (Dotted metaval)
                    _ => metaval
         pure (tm, gexpty)

export
checkDot : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto m : Ref MD Metadata} ->
           {auto u : Ref UST UState} ->
           {auto e : Ref EST (EState vars)} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           RigCount -> ElabInfo ->
           NestedNames vars -> Env Term vars ->
           FC -> DotReason -> RawImp -> Maybe (Glued vars) ->
           Core (Term vars, Glued vars)
checkDot rig elabinfo nest env fc reason tm Nothing
    = throw (GenericMsg fc ("Dot pattern not valid here (unknown type) "
                            ++ show tm))
checkDot rig elabinfo nest env fc reason tm (Just gexpty)
    = if dotAllowed (elabMode elabinfo)
        then do (wantedTm, wantedTy) <- check rig
                                              ({ elabMode := InExpr }
                                                  elabinfo)
                                              nest env
                                              tm (Just gexpty)
                registerDot rig env fc reason wantedTm gexpty
        else throw (GenericMsg fc ("Dot pattern not valid here (Not LHS) "
                                   ++ show tm))
  where
    dotAllowed : ElabMode -> Bool
    dotAllowed (InLHS _) = True
    dotAllowed InTransform = True
    dotAllowed _ = False
