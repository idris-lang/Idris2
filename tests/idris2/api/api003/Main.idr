module Main

import Libraries.Text.Distance.Levenshtein

main : IO ()
main = for_ cases $ \(x, y) => do
  d <- compute x y
  putStrLn "[\{x}] [\{y}] = \{show d}"
  where
    cases : List (String, String)
    cases = [ ("", ""), ("", "a"), ("a", "")
            , ("", "λx"), ("λx", "")
            , ("aλb", "aλb"), ("aλb", "ab"), ("ab", "aλb")
            , ("a", "b"), ("1", "2"), ("a", "1"), ("!", "?")
            ]
