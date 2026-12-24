module Pair

public export
data P : Type -> Type -> Type where
  MkP : a -> b -> P a b

public export
first : P a b -> a
first (MkP x y) = x

public export
second : P a b -> b
second (MkP x y) = y

%pair P first second
