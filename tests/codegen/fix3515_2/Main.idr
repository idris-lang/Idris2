underLet : Nat -> Nat
underLet n =
    let m = n in
    case m of
        Z => 0
        S _ => 1

underPi : Nat -> Type
underPi n = (x : Nat) -> case n of
    Z => Nat
    S _ => Nat
