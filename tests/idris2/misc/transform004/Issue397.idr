import Debug.Trace

id1 : a -> a
id1 x = trace "id1" x

id2 : a -> a
id2 x = trace "id2" x

%transform "id1-id1" id1 (id1 x) = x

main : IO ()
main = do
  printLn $ id1 $ id1 $ id1 $ id1 $ id1 "val1"
  printLn $ id2 $ id2 $ id2 $ id2 $ id2 "val2"
