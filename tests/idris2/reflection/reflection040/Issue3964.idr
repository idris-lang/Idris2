import Language.Reflection

%language ElabReflection

record Foo where
  constructor MkFoo
  field : String

setFld : String -> Foo -> Foo
setFld x y = %runElab check $ IUpdate EmptyFC [ISetField [UN $ Basic $ "field"] `(x)] `(y)

updateFld : (String -> String) -> Foo -> Foo
updateFld f x = %runElab check $ IUpdate EmptyFC [ISetFieldApp [UN $ Basic $ "field"] `(f)] `(x)
