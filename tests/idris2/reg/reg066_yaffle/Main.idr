dup : Nat -> Type -> Type
dup Z a = a
dup (S n) a = (dup n a, dup n a)

data Box : Type -> Type where
  MkBox : {0 a : Type} -> Box a

test : (x, y : Type) -> x = y -> Box (dup 20 x)
test _ _ prf = rewrite prf in MkBox
