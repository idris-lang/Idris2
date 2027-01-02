module Main

namespace Bar
  export %noinline
  baz : Int -> Int
  baz x = x + 1

%noinline
Bar_baz : Int -> Int
Bar_baz x = x + 2

namespace A_B
  export %noinline
  f : Int -> Int
  f x = x - 1

namespace A.B
  export %noinline
  f : Int -> Int
  f x = x - 2

namespace Ops
  export %noinline
  (+) : Int -> Int -> Int
  (+) x y = prim__add_Int x y

  export %noinline
  x2b : Int -> Int -> Int
  x2b x y = x - y

  export %noinline
  Z2bZ : Int -> Int -> Int
  Z2bZ x y = y - x

%noinline
Ops__plus : Int -> Int -> Int
Ops__plus x y = x * y

%noinline
(.value) : Int -> Int
x.value = x + 4

%noinline
rf__value : Int -> Int
rf__value x = x + 5

%noinline
rec__value : Int -> Int
rec__value x = x + 6

-- A reserved word in JavaScript.
%noinline
delete : Int -> Int
delete x = x + 7

main : IO ()
main = do
  x <- the (IO Int) (cast <$> getLine)
  printLn [Bar.baz x, Bar_baz x]
  printLn [A_B.f x, A.B.f x]
  printLn [Ops.(+) x 3, Ops.x2b x 3, Ops__plus x 3, Ops.Z2bZ x 3]
  printLn [x.value, rf__value x, rec__value x, delete x]
