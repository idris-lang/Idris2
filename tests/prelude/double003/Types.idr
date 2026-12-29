doubles : List Double
doubles = [nan, -inf, -1.0, 0.0, 1.0, inf]

cases : List (Double, Double)
cases = [| (doubles, doubles) |]

main : IO ()
main = do
  for_ cases $ \(x, y) => printLn $ min x y
  for_ cases $ \(x, y) => printLn $ max x y
