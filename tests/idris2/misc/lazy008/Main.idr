delayDotted : (a : Type) -> a = Lazy () -> Lazy a
delayDotted .(Lazy ()) Refl = ()

forceDotted : (a : Type) -> a = Lazy () -> Lazy a -> ()
forceDotted .(Lazy ()) Refl x = x
