module Issue2790

%default total

data Tag : Type -> Type where
  BoolTag : Tag Bool
  OrderingTag : Tag Ordering

check : {0 a : Type} -> a -> Tag a -> String
check False BoolTag = "BAD"
check True BoolTag = "other"
check LT OrderingTag = "GOOD"
check EQ OrderingTag = "other"
check GT OrderingTag = "other"

main : IO ()
main = putStrLn (check LT OrderingTag)
