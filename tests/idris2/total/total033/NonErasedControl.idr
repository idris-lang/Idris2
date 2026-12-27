module NonErasedControl

%default total

data P : Nat -> Type where
  MkP : (n : Nat) -> P n

step : (n : Nat) -> P n -> P n
step n _ = MkP n

bad : (n : Nat) -> P n
bad n = step n (bad n)
