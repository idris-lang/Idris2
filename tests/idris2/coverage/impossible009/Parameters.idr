parameters (a : Type)
  data X = MkX

  parameters (b : Type)
    foo : X -> Void -> Type
    foo MkX _ impossible
