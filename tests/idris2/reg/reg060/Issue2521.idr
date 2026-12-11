f : {a : Type} -> List a
f = g where
  g : {a : Type} -> List a
  g = Nil {a} -- explicit use of the name `a` inside the body

f' : (ty : Type) -> (tyList : List ty) => List ty
f' a = g' a where
  g' : (ty : Type) -> (tyList : List ty) => List ty
  g' b = do
    x <- tyList -- explicit use of the name `tyList` inside the body
    pure x
