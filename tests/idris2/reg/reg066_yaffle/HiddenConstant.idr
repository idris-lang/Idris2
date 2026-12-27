import Data.Nat

f : Nat -> Nat
f _ = S Z

eq : Z = S Z
eq = believe_me ()

test : (f Z, Z) = (S Z, Z)
test = rewrite eq in Refl
