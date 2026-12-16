module Main

record Gen (a : Type) where
    constructor G
    unG : {0 r : Type} -> (a -> r) -> r

runGen : {a : Type} -> Gen a -> a
runGen gen = unG gen id

join : Gen Int
join = G $ \k => runGen $
    G $ \k' => k' $ k 5
