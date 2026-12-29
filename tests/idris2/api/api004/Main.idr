module Main

import Data.List
import Data.String
import Libraries.Utils.Path
import System
import System.Info

-- Use the parser for volumes, separators and components. Requiring the
-- original spelling catches things the parser normalises or ignores.
plainByParsing : String -> Bool
plainByParsing s =
  case parse s of
    p@(MkPath Nothing _ (x :: xs) False) =>
      not isWindows && show p == s && all named (x :: xs)
    _ => False
  where
    -- Even a Normal component like "..." must have more than dots and spaces.
    named : Body -> Bool
    named (Normal text) = trim (pack $ filter (/= '.') $ unpack text) /= ""
    named _ = False

-- All short strings over path punctuation, whitespace and ordinary text.
strings : Nat -> List String
strings Z = [""]
strings (S k) = "" :: [strCons c s | s <- strings k, c <- unpack "a. /\\:?\tλ"]

paths : List String
paths = nub [root ++ joinBy sep parts ++ end |
             root <- ["", "/", "//", "./", "\\"],
             sep <- ["/", "//"], end <- ["", "/"],
             parts <- [[]] ++ map singleton names
                        ++ [[x, y] | x <- names, y <- names]
                        ++ [["a", x, "c"] | x <- names]]
  where
    names : List String
    names = [ "a", "Foo.idr", ".", "..", "...", " ", " x", "x ", ".x", "x."
            , "", "a b", "é", "\t", "c:", "a?b", "a\\b", "2025081600", ". ", " ." ]

main : IO ()
main = do
  let cases = strings 5 ++ paths
  let bad = filter (\s => isPlainPath s /= plainByParsing s) cases
  for_ (take 5 bad) $ \s =>
    putStrLn "isPlainPath \{show s} returned \{show (isPlainPath s)}, expected \{show (plainByParsing s)}"
  let short = filter (\s => length s < 5) paths
  -- (/>) parses the right operand even when both strings look plain.
  let wrong = [(l, r) | l <- short, r <- short, (l </> r) /= show (parse l /> r)]
  for_ (take 5 wrong) $ \(l, r) =>
    putStrLn "\{show l} </> \{show r} returned \{show (l </> r)}, expected \{show (show (parse l /> r))}"
  unless (null bad && null wrong) exitFailure
  putStrLn "\{show (length cases)} classifications, \{show (length short * length short)} joins"
