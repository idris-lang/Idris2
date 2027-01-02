module Main

import Data.SortedMap
import Data.SortedMap.Dependent
import Data.SortedSet

orders : Foldable f => a -> f a -> (List a, List a)
orders z xs = (foldr (::) [z] xs, foldl (flip (::)) [z] xs)

Payload : Nat -> Type
Payload Z = String
Payload (S _) = Nat

entry : (k : Nat ** Payload k) -> String
entry (Z ** s) = s
entry (S _ ** n) = show n

-- Build the input without a list so that only the fold tests stack use.
buildSet : Nat -> SortedSet Nat -> SortedSet Nat
buildSet Z s = s
buildSet (S k) s = buildSet k (SortedSet.insert k s)

main : IO ()
main = do
  let d : SortedDMap Nat Payload
      d = Dependent.fromList [(2 ** 22), (0 ** "z"), (1 ** 11)]
  printLn (Dependent.keys d, map entry (Dependent.values d))
  printLn (Dependent.foldr (\kv, xs => entry kv :: xs) ["end"] d,
           Dependent.foldl (\xs, kv => entry kv :: xs) ["end"] d)

  let m : SortedMap Nat String
      m = SortedMap.fromList [(4, "d"), (1, "a"), (2, "old"), (3, "c"), (2, "b"), (5, "b")]
  printLn (SortedMap.toList m)
  printLn (SortedMap.keys m, SortedMap.values m)
  printLn (orders "end" m)
  printLn (orders "end" (the (SortedMap Nat String) empty))

  printLn (orders Z (SortedSet.fromList [3, 1, 2, 1]))
  printLn (orders Z (SortedSet.singleton 1))
  printLn (foldr (\_, n => S n) Z (buildSet 20000 empty))
