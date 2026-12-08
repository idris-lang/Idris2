foo : Type -> Int
foo a = do
  let n1 = 1
  let data X = MkX
  let n2 = 2
  let bar : Type -> Int
      bar b = do
        let n3 = 3
        let baz : X -> Void -> Type
            baz MkX _ impossible
        n1 + n2 + n3
  bar a
