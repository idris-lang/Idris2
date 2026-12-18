data MSF : (i : Type) -> (o : Type) -> Type where
  Arr  :  (i -> o) -> MSF i o
  Par  :  MSF i1 o1 -> MSF i2 o2 -> MSF (i1, i2) (o1, o2)
  Fan  :  MSF i o1 -> MSF i o2 -> MSF i (o1, o2)

step : i -> MSF i o -> (o, MSF i o)
step v c@(Arr f)    = (f v, c)

step (v1,v2) (Par sf1 sf2)  =
  let (o1,sf1') = step v1 sf1
      (o2,sf2') = step v2 sf2
   in ((o1,o2), Par sf1' sf2')

step v (Fan sf1 sf2)  =
  let (o1,sf1') = step v sf1
      (o2,sf2') = step v sf2
   in ((o1,o2), Fan sf1' sf2')

one : Int
one = 1

main : IO ()
main = printLn . fst $ step one (Fan (Arr id) (Arr id))
