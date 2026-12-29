module Rule

foo : a
bar : List a -> List a -> ()

export
baz : (a : Type) -> () -> List a -> ()
%transform "baz/bar" baz (List a) _ xs = bar foo xs
