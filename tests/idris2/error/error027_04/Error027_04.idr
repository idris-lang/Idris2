import System.File

partial
nestedDefault : (Bool, Bool) -> Integer
nestedDefault p =
  case p of
    (True, False) => 0
    (False, _) => 1

partial
main : IO ()
main = do
  printLn $ nestedDefault (True, False)
  printLn $ nestedDefault (False, True)
  printLn $ nestedDefault (False, False)
  fflush stdout
  printLn $ nestedDefault (True, True)
