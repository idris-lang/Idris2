import Data.Singleton

X : () -> ()

foo : Singleton (X x) -> ()
foo (Val u@(X _)) = let () = X u in ()
