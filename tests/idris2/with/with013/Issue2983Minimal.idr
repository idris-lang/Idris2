Predicate : Nat -> Type

outer : (m : Nat) -> Predicate m -> ()
outer n _ = () where
  inner : Nat -> ()
  inner n with ()
    _ | _ = ()
