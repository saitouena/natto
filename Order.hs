module Order where

import PolynomialAlgebra
import Precedence

data Order = PolyNat Algebra
           | PolyInt Algebra
           | PolyNegInt Algebra
           | WPO Algebra Precedence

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
  show (WPO a p) =
    "weighted path orer with linear polynomial on natural numbers:\n" ++
    "\n" ++
    showAlgebra a ++
    "\n" ++
    showPrecedence p
