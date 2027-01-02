module Main

-- Keep the casts in the generated C.
%noinline
fromBits : Bits32 -> (Int32, Int64, Int)
fromBits n = (cast n, cast n, cast n)

%noinline
widen : Int16 -> Int32
widen n = cast n

main : IO ()
main = do
  -- Compare the folded Int64 literal with the runtime conversion below.
  printLn (the Int64 (cast (the Bits32 0xffffffff)))
  printLn (fromBits 0x7fffffff)
  printLn (fromBits 0x80000000)
  printLn (fromBits 0xffffffff)
  printLn (widen (-1234))
