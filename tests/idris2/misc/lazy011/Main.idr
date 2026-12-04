swapLazyInf : Lazy (Inf a) -> Inf (Lazy a)
swapLazyInf x = x

swapInfLazy : Inf (Lazy a) -> Lazy (Inf a)
swapInfLazy x = x

addInf : Lazy (Lazy (Lazy a)) -> Inf (Lazy (Lazy (Lazy a)))
addInf x = x

removeInf : Inf (Lazy (Lazy (Lazy a))) -> Lazy (Lazy (Lazy a))
removeInf x = x
