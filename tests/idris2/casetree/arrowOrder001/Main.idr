module Main

Dom : Type -> Type
Dom (a -> b) = a
Dom _ = ()

Cod : Type -> Type
Cod ((x : Nat) -> b) = b Z
Cod _ = ()

domValue : Dom (Nat -> Bool)
domValue = 42

codValue : Cod (Nat -> Bool)
codValue = True

main : IO ()
main = do
  printLn domValue
  printLn codValue
