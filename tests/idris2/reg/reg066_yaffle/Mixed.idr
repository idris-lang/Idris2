import Data.Nat

test : (k : Nat) -> (k * 1, S k * 1) = (k, S k)
test k = rewrite multOneRightNeutral k in Refl
