module Order where

import Polynomial
import Precedence
import Status

data Order = PolyNat Algebra
           | PolyInt Algebra
           | PolyNegInt Algebra
           | WPO Algebra Precedence Status

instance Show Order where
  show (PolyNat a) =
    "linear polynomial interpretations on natural numbers:\n" ++
    "\n" ++
    showAlgebra a
  show (PolyInt a) =
    "linear polynomial interpretations on integers:\n" ++
    "\n" ++
    showAlgebra a
  show (PolyNegInt a) =
    "linear polynomial interpretations on negative integers:\n" ++
    "\n" ++
    showAlgebra a
  show (WPO a p st) =
    "weighted path orer with linear polynomial on natural numbers:\n" ++
    "\n" ++
    showAlgebra a ++
    "\n" ++
    showPrecedence p ++
    "\n" ++
    showStatus st
