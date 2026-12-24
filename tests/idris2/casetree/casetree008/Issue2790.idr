data T : Type -> Type where
  T1 : T Bool
  T2 : T (Maybe Bool)

bar : {0 t : Type} -> t -> T t -> Int
bar True T1 = 1
bar False T1 = 2
bar (Just False) T2 = 203
bar (Just True) T2 = 204
bar Nothing T2 = 205

main : IO ()
main = printLn $ bar True T1
