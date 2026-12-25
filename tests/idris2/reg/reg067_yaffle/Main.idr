import Data.Vect

data Box : Nat -> Type where
  MkBox : {0 n : Nat} -> Box n

boxTy : Vect n Nat -> Type
boxTy xs = Box (case xs of
                  [] => 0
                  x :: xs => x)

box : {n : Nat} -> {xs : Vect n Nat} -> boxTy xs
box = MkBox

test : {n : Nat} -> (xs : Vect n Nat) -> boxTy xs
test xs = box
