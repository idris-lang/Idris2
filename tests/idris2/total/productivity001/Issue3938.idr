import Data.List.Lazy

%default total

%tcinline
inf : a -> Inf a
inf x = x

repeat : a -> LazyList a
repeat x = x :: inf (repeat x)
