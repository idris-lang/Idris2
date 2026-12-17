import Data.IORef

-- A zero-argument definition is evaluated at most once: every use sees the
-- same reference (issue #3829).
counter : IORef Int
counter = unsafePerformIO (newIORef 0)

increment : IO Int
increment = do
  n <- readIORef counter
  writeIORef counter (n + 1)
  pure n

-- ... also when it is a function, and when it is used from another function
step : Int -> Int
step = unsafePerformIO (do putStrLn "evaluating step"; pure (+ 1))

twice : Int -> Int
twice x = step (step x)

main : IO ()
main = do
  -- Scheme can evaluate step at load time. Use it before any other output
  -- so we check that it runs once regardless of when it runs.
  printLn (twice 1)
  printLn (twice 2)
  a <- increment
  b <- increment
  c <- increment
  printLn [a, b, c]
