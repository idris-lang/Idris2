import Data.List.Lazy
import Data.DPair

data All : (0 p : a -> Type) -> LazyList a -> Type where
  Nil  : All p Nil
  (::) : {0 x : a} -> p x -> Lazy (All p xs) -> All p (x :: xs)

pushIn : (xs : LazyList a) -> (0 _ : All p xs) -> LazyList $ Subset a p
pushIn []            []      = []
pushIn (x::Delay xs) (p::ps) = Element x p :: pushIn xs ps
