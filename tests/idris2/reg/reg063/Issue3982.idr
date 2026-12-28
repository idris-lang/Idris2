data All2 : (0 p : a -> b -> Type) -> List a -> List b -> Type where
shiftRightAppOut : (g : a -> b) -> All2 (\x, y => f x (g y)) xs ys -> All2 f xs (g <$> ys)
