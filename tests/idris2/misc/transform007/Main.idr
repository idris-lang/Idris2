interface Iface a where
  value : a

[Foo] Iface String where
  value = "foo"

[Bar] Iface String where
  value = "bar"

[Baz] Iface String where
  value = "baz"

%transform "foo/bar" value @{Foo} = value @{Bar}
%transform "bar/baz" value @{Bar} = value @{Baz}

main : IO ()
main = putStrLn $ value @{Foo}
