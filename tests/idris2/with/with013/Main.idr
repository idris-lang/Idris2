outer : (n : Nat) -> Bool
outer n = inner True where
  inner : Bool -> Bool
  inner n with (not n)
    _ | m = n
