data X : (() -> Type) -> Type where
  MkX : f () -> X f

data Y : X f -> Type where
  MkY : () -> Y (MkX a)
