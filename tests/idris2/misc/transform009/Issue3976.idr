[EmptySemigroup] Semigroup String where
  _ <+> _ = ""

[EmptyMonoid] Monoid String using EmptySemigroup where
  neutral = ""

string : String
string = concat @{EmptyMonoid} ["hello", " ", "world", "!"]

stringIsEmpty : Main.string = ""
stringIsEmpty = Refl

main : IO ()
main = putStrLn string
