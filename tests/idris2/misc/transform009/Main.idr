interface Iface a where
  value : a

Iface String where
  value = "foo"

[Bar] Iface String where
  value = "bar"

[Baz] Iface String where
  value = "baz"

-- This rule shoul be applied only for default implementation of Iface
%transform "foo/bar" value {a=String} = value @{Baz}

main : IO ()
main = do
  putStrLn value
  putStrLn $ value @{Bar}
