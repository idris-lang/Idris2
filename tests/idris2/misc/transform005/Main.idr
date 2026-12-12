import Debug.Trace

foo : Int -> Int
foo x = trace "foo" x

bar : Int -> Int
bar x = trace "bar" x

baz : Int -> Int
baz x = trace "baz" x

%transform "foo-lambda" foo = \x => x
%transform "bar-let" bar x = let y = x + 1 in y
%transform "baz-lambda-let" baz = \x => let y = x + 1 in y

main : IO ()
main = do
  printLn $ foo 42
  printLn $ bar 42
  printLn $ baz 42
