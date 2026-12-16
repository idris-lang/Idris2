import Language.Reflection

%language ElabReflection

inType : Bool -> {default ? u : Int} -> Nat
inType = %runElab check $
      ILam EmptyFC MW ExplicitArg (Just `{b}) `(Bool) $
      ILam EmptyFC MW (DefImplicit `(42)) (Just `{u}) `(Int) `(Z)

inValue : Bool -> {default 42 u : Int} -> Nat
inValue = %runElab check $
      ILam EmptyFC MW ExplicitArg (Just `{b}) `(Bool) $
      ILam EmptyFC MW (DefImplicit `(_)) (Just `{u}) `(Int) `(Z)
