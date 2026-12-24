sem : {a : Type} -> a -> Unit
sem _ = ()

0 Preserves : {sig : Type} ->
  (a : (r : Unit -> Unit -> Type ** (x, z : Unit) -> r x z)) ->
  (Unit -> Unit) -> Type
Preserves a h = fst a (h (sem a)) ()

comp : {c : (r : Unit -> Unit -> Type ** (x, z : Unit) -> r x z)} ->
  (Unit -> Unit) ->
  (h : Unit -> Unit ** Preserves {sig} c h)
comp g = (g ** snd c _ _)
