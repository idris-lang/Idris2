module Unrelated

-- Does not import Pair, so the `%pair` there must not be seen here, even when
-- the same process has just built it.
export
f : Int -> Int
f x = prim__add_Int x x
