module Main

import Data.IORef
import System.Concurrency

fib : Int -> Int
fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)

-- Counts the evaluations of `body`. `main` uses it before it starts a thread.
evals : IORef Int
evals = unsafePerformIO (newIORef 0)

-- Takes long enough for every thread to arrive while the first one is still
-- evaluating it, and returns a new reference.
%noinline
body : Int -> IORef Int
body n = unsafePerformIO $ do
  modifyIORef evals (+ 1)
  let k = fib n
  newIORef (k - k)

-- 1. an ordinary constant
plain : IORef Int
plain = body 27

-- 2. a constant that can reach a crash
partial
viaPartial : IORef Int
viaPartial = if fib 2 == 1 then body 27 else idris_crash "not reached"

-- 3. a Lazy constant
lazyC : Lazy (IORef Int)
lazyC = body 27

-- Adds one to the counter it was given, under the lock.
%noinline
bump : IORef Int -> Mutex -> IO ()
bump c lock = do
  mutexAcquire lock
  modifyIORef c (+ 1)
  mutexRelease lock

-- Waits for the signal, then takes the constant (outside the lock) and adds
-- one to it.
worker : IORef Bool -> Mutex -> (() -> IORef Int) -> IO ()
worker go lock get = do
  wait
  bump (get ()) lock
 where
  wait : IO ()
  wait = do
    False <- readIORef go | True => pure ()
    wait

-- Eight threads use the constant for the first time, all at once.
run : String -> (() -> IORef Int) -> IO ()
run name get = do
  writeIORef evals 0
  go <- newIORef False
  lock <- makeMutex
  ts <- for [1 .. 8] (\_ => fork (worker go lock get))
  writeIORef go True
  for_ ts (\t => threadWait t)
  putStrLn $ name ++ ": evaluated " ++ show !(readIORef evals)
          ++ " time(s), counter " ++ show !(readIORef (get ()))

partial
main : IO ()
main = do
  run "plain" (\_ => plain)
  run "viaPartial" (\_ => viaPartial)
  run "lazyC" (\_ => lazyC)
