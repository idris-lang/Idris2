slow : Nat -> String
slow _ = "slow"

fast : Nat -> String
fast _ = "fast"

%transform "slowToFast" slow = fast

%spec n
withSpec : (n : Nat) -> Nat -> String
withSpec Z x = slow x
withSpec (S k) x = withSpec k x

withoutSpec : (n : Nat) -> Nat -> String
withoutSpec Z x = slow x
withoutSpec (S k) x = withoutSpec k x

main : IO ()
main = do
  putStrLn (withSpec 2 0)
  putStrLn (withoutSpec 2 0)
