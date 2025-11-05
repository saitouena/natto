module Algebra where

import Term
import Rule
import INF
import SMT
import qualified Polynomial as P
import qualified PolyNat

data Algebra = PolyNat P.Algebra
data Class = PN

instance Show Algebra where
  show (PolyNat a) = 
    "linear polynomial interpretations on natural numbers:\n" ++
    "\n" ++
    P.showAlgebra a

data Encoder =  Encoder {
  _side_condition :: INFProblem -> Signature -> Formula,
  _geq :: Rule -> Formula, -- ⩾_A
  _gt :: Rule -> Formula, -- >_A
  _weakly_simple :: (String, Int) -> Int -> Formula, -- weak simplicity of ⩾_A, for GWPO, 0-indexed
  _decode :: Model -> Signature -> Algebra
}


encoder :: Int -> Class -> Encoder
encoder k PN = Encoder {
  _side_condition = PolyNat.side_condition k,
  _geq = PolyNat.encodeGeqA k,
  _gt = PolyNat.encodeGeqA k,
  _weakly_simple = PolyNat.weakly_simple k,
  _decode = d
}
  where
    d m s = PolyNat (PolyNat.decode k m s)
