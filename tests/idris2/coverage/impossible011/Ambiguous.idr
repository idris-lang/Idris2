Z : Nat -> Nat
Z = S

S : Nat
S = Z

foo : (b : Nat) -> Void -> Nat
foo Z _ impossible
foo (S n) _ impossible
