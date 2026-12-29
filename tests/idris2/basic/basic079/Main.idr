makeLazy : Type -> Type
makeLazy = Lazy

makeLazies : List Type -> List Type
makeLazies = map Lazy

makeLazies' : List Type -> List Type
makeLazies' xs = map Lazy xs

makeInf : Type -> Type
makeInf = Inf

makeInfs : List Type -> List Type
makeInfs = map Inf

makeInfs' : List Type -> List Type
makeInfs' xs = map Inf xs

delayList : List a -> Lazy $ List a
delayList = Delay

forceList : Lazy (List a) -> List a
forceList = Force

mapDelay : List a -> List $ Lazy a
mapDelay = map Delay

mapDelay' : List a -> List $ Lazy a
mapDelay' xs = map Delay xs

isJustLazy : Lazy (Maybe a) -> Bool
isJustLazy (Delay $ Just _) = True
isJustLazy (Delay Nothing) = False

applyLazy : Lazy (a -> b) -> a -> b
applyLazy f x = Force f x

data MyStream a = (::) a (Inf $ MyStream a)

replicate : a -> MyStream a
replicate x = x :: (Delay $ replicate x)
