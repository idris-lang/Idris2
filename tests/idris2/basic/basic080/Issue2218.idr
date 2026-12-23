-- If automatic delays in such cases are supported in the future,
-- we should verify that this function behaves correctly at runtime.
bug : Int -> Bool
bug a =
  let f = \y => case y == a of { True => True ; False => False }
  in  or [ f y | y <- [0..10] ]
