module MutualErased

data Empty : Type where

step2 : (0 contra : Empty) -> Empty
step2 _ impossible

mutual
  total f : Empty
  f = step2 g

  total g : Empty
  g = f
