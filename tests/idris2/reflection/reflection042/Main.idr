import Language.Reflection

%language ElabReflection

erased : (0 _ : Integer) -> Integer
erased = %runElab check `(\0 x => 42)

linear : (1 _ : Integer) -> Integer
linear = %runElab check `(\1 x => x)

erasedInfer : (0 _ : Integer) -> Integer
erasedInfer = %runElab check `(\x => 42)

linearInfer : (1 _ : Integer) -> Integer
linearInfer = %runElab check `(\x => x)

unrestrictedInfer : (_ : Integer) -> Integer
unrestrictedInfer = %runElab check `(\x => x)
