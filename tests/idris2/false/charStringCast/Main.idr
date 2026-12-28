module Main

import Data.So

bad : (b : Bool) -> (0 _ : So b) -> ()
bad True  _   = ()
bad False prf = void $ absurd prf

failing "Mismatch"
  main : IO ()
  main = pure $ bad ("\\955" == cast 'λ') Oh
