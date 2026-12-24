f : Nat -> Void -> Nat
f _ = \case _ impossible

t : f 0 = f 0
t = Refl {x = f _}
