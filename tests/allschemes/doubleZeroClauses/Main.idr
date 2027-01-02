module Main

import Language.Reflection

%language ElabReflection

%noinline
pick : Double -> Int -> Int

-- Use reflection to put a negative zero literal in the pattern.
definition : Decl
definition =
  let minus = IPrimVal EmptyFC (Db (-0.0))
   in IDef EmptyFC `{ pick }
        [ PatClause EmptyFC `(pick 0.0 0) `(1)
        , PatClause EmptyFC `(pick ~minus 1) `(2)
        , PatClause EmptyFC `(pick 0.0 _) `(3)
        , PatClause EmptyFC `(pick ~minus _) `(4)
        , PatClause EmptyFC `(pick _ _) `(5)
        ]

%runElab declare [definition]

main : IO ()
main = do
  printLn [pick 0.0 0, pick 0.0 1, pick 0.0 2]
  printLn [pick (-0.0) 0, pick (-0.0) 1, pick (-0.0) 2]
