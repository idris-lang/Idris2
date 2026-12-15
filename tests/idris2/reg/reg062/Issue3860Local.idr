import Data.Singleton

foo : {xs : List a} -> Singleton (xs ++ ys) -> Singleton ys
foo (Val u@(_ ++ _)) =
  let x : Singleton ys

      Val _ := x
   in ?foo_rhs
