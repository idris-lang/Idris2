module Main

import System.Directory

main : IO ()
main = do
  Just here <- currentDir | Nothing => putStrLn "no working directory"
  Right () <- createDir "build/gone" | Left _ => putStrLn "mkdir failed"
  True <- changeDir "build/gone" | False => putStrLn "chdir failed"
  removeDir "../gone"
  printLn !(currentDir)
  True <- changeDir here | False => putStrLn "cannot return"
  printLn (!(currentDir) == Just here)
