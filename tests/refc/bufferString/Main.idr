module Main

import Data.Buffer

main : IO ()
main = do
  Just buf <- newBuffer 6 | Nothing => putStrLn "allocation failed"
  setString buf 0 "abcdef"
  before <- getString buf 1 4
  setString buf 1 "1234"
  putStrLn before
  putStrLn !(getString buf 1 4)
  printLn (!(getString buf 6 0) == "")
  setBits8 buf 2 0
  putStrLn !(getString buf 1 4)
