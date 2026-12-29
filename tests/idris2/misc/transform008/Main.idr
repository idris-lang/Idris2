import Data.Nat

foo : (n : Nat) -> IsSucc n -> String
foo _ _ = "foo"

%transform "foo/bar" foo .(S n) ItIsSucc = "bar"

main : IO ()
main = putStrLn $ foo 42 ItIsSucc
