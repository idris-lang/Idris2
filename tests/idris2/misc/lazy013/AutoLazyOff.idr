%auto_lazy off

lazy : Lazy (Int -> Int)

foo : Int -> Int
foo = Force lazy

foo' : Int -> Int
foo' = lazy

bar : Int
bar = (Force lazy) 42

bar' : Int
bar' = lazy 42
