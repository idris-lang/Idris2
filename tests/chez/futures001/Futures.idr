module Futures

import System
import System.Concurrency
import System.Future

constant : IO ()
constant = do
  let a = await $ fork "String"
  putStrLn a

-- A missing signal should fail the test instead of hanging the suite.
waitFor : Channel () -> IO ()
waitFor ch = do
  Just () <- channelGetWithTimeout ch 10000
    | Nothing => die "Timed out waiting for a future"
  pure ()

simpleIO : IO ()
simpleIO = do
  -- Start every worker before releasing any of them.
  workers <- for ["Foo", "Bar", "Idris", "World"] $ \name => do
    start <- makeChannel
    worker <- forkIO $ do
      waitFor start
      pure $ "Hello " ++ name ++ "!"
    pure (start, worker)
  for_ workers $ \(start, _) => channelPut start ()
  -- Print in list order, regardless of which worker finished first.
  for_ workers $ \(_, worker) => putStrLn (await worker)

nonbind : IO (Future ())
nonbind = forkIO $ putStrLn "This shouldn't print"

erasureAndNonbindTest : IO ()
erasureAndNonbindTest = do
  first <- makeChannel
  done <- makeChannel
  _ <- forkIO $ do
    putStrLn "This line is printed"
    channelPut first ()
  notUsed <- forkIO $ do
    waitFor first
    putStrLn "This line is also printed"
    channelPut done ()
  let _ = nonbind
  let n = nonbind
  -- Both workers must run even though neither future is awaited.
  waitFor done

map : IO ()
map = do
  first <- makeChannel
  future1 <- forkIO $ do
    waitFor first
    putStrLn "#2"
    pure 2
  let future3 = map (\n => "#" ++ show (S n)) future1
  future2 <- forkIO $ do
    putStrLn "#1"
    channelPut first ()
  pure $ await future2
  putStrLn (await future3)
