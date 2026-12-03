partial
nested : Bool -> Bool -> Integer
nested x y =
  case x of
    False =>
      case y of
        False => 0
    True => 1

partial
main : IO ()
main = printLn $ nested False True
