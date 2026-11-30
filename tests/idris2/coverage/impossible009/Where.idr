foo : Type -> ()
foo a = ()
  where
    data X = MkX

    bar : Type -> ()
    bar b = ()
      where
        baz : X -> Void -> Type
        baz MkX _ impossible
