module Main

import Data.String

toText : Char -> String
toText c = cast c

samples : List Char
samples = ['\n', '\\', '\'', '"', '\127', 'λ', '🙂', 'A']

strings : List String
strings = ["\n", "\\", "'", "\"", "\127", "λ", "🙂", "A"]

-- Check reduction during type checking, including escaped characters.
folded : map Main.toText Main.samples = Main.strings
folded = Refl

main : IO ()
main = do
  input <- getLine
  let chars = map (chr . cast) (words input)
  printLn (map (map ord . unpack . toText) chars)
