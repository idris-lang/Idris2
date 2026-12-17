record X where
  constructor MkX
  left : Nat
  right : Nat

setLeft : X -> X
setLeft = { left := ?hole }
