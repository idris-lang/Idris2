module Main

import Data.Stream

-- Reports each evaluation of a constant's body.
traced : String -> a -> a
traced msg x = unsafePerformIO (do putStrLn ("  [eval " ++ msg ++ "]"); pure x)

-- 1. reaches a crash (`hd` is partial), used twice: evaluated once
partial
hd : List Nat -> Nat
hd (x :: _) = x
hd [] = idris_crash "hd of empty"

partial
viaPartial : Nat
viaPartial = traced "viaPartial" (hd [7, 8, 9])

-- 2. recursive constants
ones : Stream Nat
ones = 1 :: ones

mutual
  evens : Stream Nat
  evens = 0 :: odds
  odds : Stream Nat
  odds = 1 :: evens

partial
main : IO ()
main = do
  putStrLn "main starts"
  putStrLn "viaPartial:"; printLn viaPartial; printLn viaPartial
  putStrLn "streams:";    printLn (take 3 ones); printLn (take 4 evens)
  putStrLn "done"
