module Typo

import Language.Reflection

%language ElabReflection

-- Reflection can introduce an empty name into the set of candidates.
%runElab declare
  [ IClaim $ NoFC $ MkIClaimData MW Public [] $
      MkTy EmptyFC (NoFC (UN (Basic ""))) `(Nat) ]

someValue : Nat
someVale = 0
