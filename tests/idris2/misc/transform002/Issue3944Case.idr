slow : Nat -> String
slow _ = "slow"

fast : Nat -> String
fast _ = "fast"

%transform "slowToFast" slow = fast

inLet : Nat -> String
inLet x = let k = case x of
                    Z => slow x
                    S _ => "other"
          in k

inLetTyped : Nat -> String
inLetTyped x = let k : String
                   k = case x of
                         Z => slow x
                         S _ => "other"
               in k

inCase : Nat -> String
inCase x = case x of
             Z => slow x
             S _ => "other"

main : IO ()
main = do
  putStrLn (inLet 0)
  putStrLn (inLetTyped 0)
  putStrLn (inCase 0)
