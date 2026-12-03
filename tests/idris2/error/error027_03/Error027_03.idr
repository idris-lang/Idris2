partial
modLocal : Integer -> Integer -> Integer
modLocal x y =
  case y == 0 of
    False => prim__mod_Integer x y

partial
main : IO ()
main = printLn $ modLocal 10 0
