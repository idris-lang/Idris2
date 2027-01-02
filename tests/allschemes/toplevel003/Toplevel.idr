module Main

import Data.List
import System

-- Reports each evaluation of a constant's body.
traced : String -> a -> a
traced msg x = unsafePerformIO (do putStrLn ("  [eval " ++ msg ++ "]"); pure x)

-- 1. computed, never used: must not be evaluated at all
unused : Nat
unused = traced "unused" (length (replicate 1000 'x'))

-- 2. computed, used twice: evaluated once, at the first use
shared : Nat
shared = traced "shared" (sum [1 .. 100])

-- 3. crashes, never used
partial
hd : List Nat -> Nat
hd (x :: _) = x
hd [] = idris_crash "hd of empty"

partial
crashes : Nat
crashes = hd []

-- 4. a value: constructors, a closure, a reference to another value
pair : (Nat, Nat -> Nat)
pair = (3, (+ 1))

nested : List (Nat, Nat -> Nat)
nested = [pair, pair]

-- 5. a constant that depends on another computed constant
dependent : Nat
dependent = traced "dependent" (shared + 1)

-- 6. a constant holding a function built by a computation
adder : Nat -> Nat
adder = traced "adder" (\x => x + shared)

-- 7. a Lazy constant used twice in a branch that is not taken: the shared
--    subexpression that forces it must not be evaluated either
lazyUnused : Lazy Nat
lazyUnused = traced "lazyUnused" (sum [1 .. 20])

partial
main : IO ()
main = do
  putStrLn "main starts"
  args <- getArgs
  when (length args > 5) $ do   -- never true: keeps the unused ones alive
    printLn unused
    printLn crashes
    printLn lazyUnused
    printLn lazyUnused
  putStrLn "shared:";     printLn shared;     printLn shared
  putStrLn "nested:";     printLn (map (\p => snd p (fst p)) nested)
  putStrLn "dependent:";  printLn dependent;  printLn dependent
  putStrLn "adder:";      printLn (adder 1);  printLn (adder 2)
  putStrLn "done"
