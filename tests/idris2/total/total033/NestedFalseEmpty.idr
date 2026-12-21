module NestedFalseEmpty

data Empty : Type where

step2 : (0 contra : Empty) -> Empty
step2 _ impossible

wrap : (0 contra : Empty) -> Empty
wrap _ impossible

total falseEmpty : Empty
falseEmpty = wrap (step2 falseEmpty)
