foo : a -> Lazy a
foo x = do let y = x
           Delay
  y
