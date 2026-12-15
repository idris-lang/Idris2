import Data.Singleton

bar : {xs : List a} -> Singleton (xs ++ ys) -> ()

foo : {xs : List a} -> Singleton (xs ++ ys) -> ()
foo (Val u@(_ ++ _)) = let () = bar (Val u) in ?foo_rhs
