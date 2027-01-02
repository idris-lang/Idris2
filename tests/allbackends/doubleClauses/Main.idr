module Main

%default total

pair : Double -> Double -> Int
pair 0.5 0.5 = 1
pair 0.5 _   = 2
pair _   0.5 = 3
pair _   _   = 4

secondClause : pair 0.5 1.5 = 2
secondClause = Refl

main : IO ()
main = printLn [pair 0.5 0.5, pair 0.5 1.5, pair 1.5 0.5, pair 1.5 1.5]
