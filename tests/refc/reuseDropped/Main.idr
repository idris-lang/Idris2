module Main

import PrimIO

record Box where
  constructor MkBox
  label : String
  items : List GCAnyPtr

clear : Box -> Box
clear b = {items := []} b

display : Box -> IO ()
display b = printLn (b.label, length b.items)

make : String -> IO Box
make label = do
  p <- onCollectAny prim__getNullAnyPtr (\_ => putStrLn ("released " ++ label))
  pure (MkBox label [p])

main : IO ()
main = do
  u <- make "unique"
  display (clear u)
  s <- make "shared"
  display (clear s)
  display s
