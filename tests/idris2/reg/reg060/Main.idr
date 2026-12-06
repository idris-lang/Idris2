sameLength : List a -> List b -> Bool
sameLength [] [] = True
sameLength (_ :: xs) (_ :: ys) = sameLength xs ys
sameLength _ _ = False

f : forall a. List a -> Bool
f {a} xs = g xs where
  g : forall a. List a -> Bool
  g ys = sameLength {b = a} xs ys
