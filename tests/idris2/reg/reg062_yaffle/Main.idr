G : Bool -> Type
G b = if b then Bool else Nat

F : Maybe Bool -> Type
F (Just b) = G b
F Nothing = Type

namespace M
  export f : (m : Maybe Bool) -> Maybe (F m)
  f _ = Nothing

namespace A
  export f : () -> (b : Bool) -> Maybe (G b)
  f _ _ = Nothing

t : (b : Bool) -> Maybe (F (Just b))
t b = f () b
