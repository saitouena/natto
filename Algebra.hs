module Algebra where

import Term
import Rule
import INF
import SMT
import qualified Polynomial as P
import qualified PolynomialEncoding as PE

data Algebra = PolyNat P.Algebra
             | PolyNeg P.Algebra
data Class = PNat | PNeg

instance Show Algebra where
  show (PolyNat a) = 
    "linear polynomial interpretations on natural numbers:\n" ++
    "\n" ++
    P.showAlgebra a
  show (PolyNeg a) = 
    "linear polynomial interpretations on integers below 0:\n" ++
    "\n" ++
    P.showAlgebra a

data Encoder =  Encoder {
  _side_condition :: INFProblem -> Signature -> Formula,
  _geq :: Rule -> Formula, -- ⩾_A
  _gt :: Rule -> Formula, -- >_A
  _nlt :: Rule -> Formula, -- A ⊧ s ≮ t
  _nleq :: Rule -> Formula, -- A ⊧ s ≰ t
  _weakly_simple :: (String, Int) -> Int -> Formula, -- weak simplicity of ⩾_A, for GWPO, 0-indexed
  _decode :: Model -> Signature -> Algebra
}

encoder :: Int -> Class -> Encoder
encoder k PNat = Encoder {
  _side_condition = PE.side_condition k,
  _geq = PE.encodeGeqA k,
  _gt = PE.encodeGtA k,
  _nlt = PE.encodeGeqA k,
  _nleq = PE.encodeGtA k,
  _weakly_simple = PE.weakly_simple k,
  _decode = d
}
  where
    d m s = PolyNat (PE.decode k m s)
encoder k PNeg = Encoder {
  _side_condition = PE.side_condition_negint k,
  _geq = PE.encodeGeqA_negint k,
  _gt = PE.encodeGtA_negint k,
  _nlt = PE.encodeGeqA_negint k,
  _nleq = PE.encodeGtA_negint k,
  _weakly_simple = PE.weakly_simple_negint k,
  _decode = d
}
  where
    d m s = PolyNeg (PE.decode k m s)
