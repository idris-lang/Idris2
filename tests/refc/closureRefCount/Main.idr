module Main

-- RefC stops counting the references to an object at 65535.
-- Applying a closure must not count down from there.
references : Nat
references = 70000

data Action = MkAction Integer (Integer -> Integer)

-- The closure built here captures a reference to `f` and passes it on
-- to the application without taking another one, which would hide an
-- error in the count.
%noinline
capture : (Integer -> Integer -> Integer) -> Integer -> Action
capture f k = MkAction k (\x => f k x)

run : List Action -> Integer -> Integer
run [] acc = acc
run (MkAction _ g :: gs) acc = run gs (g acc)

%noinline
share : Nat -> (Integer -> Integer -> Integer) -> List Action -> List Action
share Z f acc = acc
share (S k) f acc = share k f (capture f 1 :: acc)

data Tree = Leaf | Node Integer Tree

data Build = MkBuild Integer (Tree -> Tree)

%noinline
captureNode : (Integer -> Tree -> Tree) -> Integer -> Build
captureNode f k = MkBuild k (\t => f k t)

-- `Node` is used as a function twice, so it becomes a top-level constant
-- and every use shares one closure.
%noinline
nodes : Nat -> List Build -> List Build
nodes Z acc = acc
nodes (S k) acc = nodes k (captureNode Node 1 :: acc)

%noinline
oneNode : Integer -> List Build
oneNode k = [captureNode Node k]

runNodes : List Build -> Integer -> Integer
runNodes [] acc = acc
runNodes (MkBuild _ g :: gs) acc = case g Leaf of
  Node n _ => runNodes gs (acc + n)
  Leaf => runNodes gs acc

main : IO ()
main = do
  let offset = cast (length (show references))
  printLn (run (share references (\k, x => x + k + offset) []) 0)
  printLn (runNodes (nodes references []) (runNodes (oneNode 5) 0))
