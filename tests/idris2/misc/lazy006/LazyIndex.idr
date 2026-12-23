namespace NS
  export
  x : Void

data X : Unit -> Type

Y : Unit -> Type
Y MkUnit = Lazy (X MkUnit)

x : X MkUnit
comp : X b -> Y b -> X MkUnit

y : X MkUnit
y = comp x x
