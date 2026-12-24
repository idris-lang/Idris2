S : a -> Unit
G : Unit -> Unit
R : Unit -> Type
r : (x : Unit) -> R x

data Wrapped a = Wrap a

0 Preserves : Unit -> Type
Preserves _ = R (G (S 42))

comp : Wrapped (Preserves u)
comp = Wrap (r _)
