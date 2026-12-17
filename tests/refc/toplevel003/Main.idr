module Main

-- RefC represents [] as NULL. It must still remember that it has
-- evaluated this definition, even when the cached value is NULL.
items : List Int
items = unsafePerformIO $ do
  putStrLn "evaluating items"
  pure []

main : IO ()
main = do
  putStrLn "before first use"
  printLn items
  printLn (1 :: items)
