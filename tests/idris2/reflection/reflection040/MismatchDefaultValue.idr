import Language.Reflection

%language ElabReflection

x : Bool -> {default 42 u : Int} -> Nat
x = %runElab check $
      ILam EmptyFC MW ExplicitArg (Just `{b}) `(Bool) $
      ILam EmptyFC MW (DefImplicit `(24)) (Just `{u}) `(Int) `(Z)
