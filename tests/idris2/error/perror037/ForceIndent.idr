foo : Lazy a -> a
foo x = do let y = x
           Force
  y
