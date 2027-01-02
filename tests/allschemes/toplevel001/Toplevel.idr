module Main

-- Reports each evaluation of a constant's body.
traced : String -> a -> a
traced msg x = unsafePerformIO (do putStrLn ("  [eval " ++ msg ++ "]"); pure x)

-- 1. a Lazy constant, used twice and passed on unforced
lazyC : Lazy Nat
lazyC = traced "lazyC" (sum [1 .. 10])

useLazy : Lazy Nat -> Nat
useLazy x = x + x

-- 2. a Lazy constant that can reach a crash and whose body is a `let`,
--    stored unforced in a record
partial
hd : List Nat -> Nat
hd (x :: _) = x
hd [] = idris_crash "hd of empty"

record Entry where
  constructor MkEntry
  name : String
  text : Lazy (Either String String)

partial
viaLet : Lazy String
viaLet = let h = hd [7, 8] in traced "viaLet" (show h ++ "!")

partial
entry : Entry
entry = MkEntry "entry" (Right viaLet)

partial
main : IO ()
main = do
  putStrLn "main starts"
  putStrLn "lazyC:";      printLn (force lazyC + lazyC); printLn (useLazy lazyC)
  putStrLn "entry:";      putStrLn (entry.name ++ ": " ++ either id id entry.text)
  putStrLn "done"
