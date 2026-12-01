foo : Type -> Void -> ()
foo () _ impossible
foo (Int, Bool) _ impossible
foo (a, b) _ impossible
foo _ _ impossible
