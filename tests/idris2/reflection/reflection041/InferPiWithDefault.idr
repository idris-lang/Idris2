import Language.Reflection

%language ElabReflection

x : ?
x = %runElab check $ ILam EmptyFC MW (DefImplicit `(42)) (Just `{y}) `(Int) `(Z)
