main : IO ()
main = do
  printLn $ isNan nan
  printLn $ isNan (-inf)
  printLn $ isNan (-0.1)
  printLn $ isNan (-1.0)
  printLn $ isNan 0.0
  printLn $ isNan 0.1
  printLn $ isNan 1.0
  printLn $ isNan inf
