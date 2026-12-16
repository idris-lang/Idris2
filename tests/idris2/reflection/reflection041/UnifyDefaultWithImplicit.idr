import Language.Reflection

%language ElabReflection

x : Bool -> {default 24 u : Int} -> {default 42 v : Int} -> Nat
x = %runElab check $
      ILam EmptyFC MW ExplicitArg (Just `{b}) `(Bool) $
      ILam EmptyFC MW ImplicitArg (Just `{u}) `(Int) $
      ILam EmptyFC MW (DefImplicit `(42)) (Just `{v}) `(Int) `(Z)
