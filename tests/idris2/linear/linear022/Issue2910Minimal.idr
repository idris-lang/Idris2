data X : Type where
  MkX : Lazy X -> X

data Y : X -> Type where
  MkY : (0 x : X) -> Y (MkX x)

foo : X -> ()
foo _ = ()

bar : (x : X) -> Y x -> ()
bar (MkX x) (MkY x) = foo x

baz : (x : Lazy ()) -> (0 y : ()) -> x === y -> ()
baz (Delay x) x Refl = x
