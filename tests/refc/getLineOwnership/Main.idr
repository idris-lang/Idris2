module Main

main : IO ()
main = do
  first <- getLine
  blank <- getLine
  last <- getLine
  eof <- getLine
  putStrLn first
  printLn (blank == "")
  putStrLn last
  printLn (eof == "")
