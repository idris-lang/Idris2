T : (a -> Unit) -> Type
MkT : (0 f : _) -> T (\x => f x MkUnit)
