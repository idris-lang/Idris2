forceDotted : (a : Type) -> a = Lazy () -> a -> ()
forceDotted .(Lazy ()) Refl x = x
