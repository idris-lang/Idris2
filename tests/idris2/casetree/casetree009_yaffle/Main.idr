getNewArgs : List (x : a ** Maybe a) -> Unit
getNewArgs [] = ()
getNewArgs ((_ ** Just _) :: _) = ()
getNewArgs ((_ ** Nothing) :: _) = ()
