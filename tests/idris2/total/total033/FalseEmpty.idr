module FalseEmpty

data Empty : Type where

step2 : (0 contra : Empty) -> Empty
step2 _ impossible

total falseEmpty : Empty
falseEmpty = step2 falseEmpty
