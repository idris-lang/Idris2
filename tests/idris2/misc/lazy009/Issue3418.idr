lazyLambdaCase : Lazy (() -> ())
lazyLambdaCase = \x => case x of () => ()

lazyNestedLambdaCase : Lazy (Lazy (() -> ()))
lazyNestedLambdaCase = \x => case x of () => ()

dottedLambdaCase : (a : Type) -> a = (() -> ()) -> a
dottedLambdaCase .(() -> ()) Refl = \x => case x of () => ()

dottedLazyLambdaCase : (a : Type) -> a = Lazy (() -> ()) -> a
dottedLazyLambdaCase .(Lazy (() -> ())) Refl = \x => case x of () => ()

dottedLambdaLazyResultCase : (a : Type) -> a = (() -> ()) -> Lazy a
dottedLambdaLazyResultCase .(() -> ()) Refl = \x => case x of () => ()

dottedLazyLambdaLazyResultCase : (a : Type) -> a = Lazy (() -> ()) -> Lazy a
dottedLazyLambdaLazyResultCase .(Lazy (() -> ())) Refl = \x => case x of () => ()

lazyLambda : Lazy (() -> ())
lazyLambda = \() => ()

lazyNestedLambda : Lazy (Lazy (() -> ()))
lazyNestedLambda = \() => ()

dottedLambda : (a : Type) -> a = (() -> ()) -> a
dottedLambda .(() -> ()) Refl = \() => ()

dottedLazyLambda : (a : Type) -> a = Lazy (() -> ()) -> a
dottedLazyLambda .(Lazy (() -> ())) Refl = \() => ()

dottedLambdaLazyResult : (a : Type) -> a = (() -> ()) -> Lazy a
dottedLambdaLazyResult .(() -> ()) Refl = \() => ()

dottedLazyLambdaLazyResult : (a : Type) -> a = Lazy (() -> ()) -> Lazy a
dottedLazyLambdaLazyResult .(Lazy (() -> ())) Refl = \() => ()
