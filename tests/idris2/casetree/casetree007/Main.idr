foo : (0 x : Int) -> (y : Int) -> x = y -> Int
foo x x Refl = x

bar : (x : Int) -> (0 y : Int) -> x = y -> Int
bar x x Refl = x
