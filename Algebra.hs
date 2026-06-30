module Algebra where

import Term
import Rule
import SMT
import qualified Polynomial as P
import qualified PolynomialEncoding as PE
import qualified Finite as F
import qualified EncodingFinite as FE

data Algebra = PolyNat P.Algebra
             | PolyNeg P.Algebra
             | Finite F.Algebra
data Class = PNat | PNeg | Fin

instance Show Algebra where
  show (PolyNat a) = 
    "linear polynomial interpretations on natural numbers:\n" ++
    "\n" ++
    P.showAlgebra a
  show (PolyNeg a) = 
    "linear polynomial interpretations on integers below 0:\n" ++
    "\n" ++
    P.showAlgebra a
  show (Finite a) = 
    "finite algebra:\n" ++
    "\n" ++
    F.show_algebra a

data Encoder =  Encoder {
  _well_defined:: Signature -> Formula,
  _eq :: Rule -> Formula, -- =A
  _geq :: Rule -> Formula, -- ⩾_A
  _gt :: Rule -> Formula, -- >_A
  _nlt :: Rule -> Formula, -- A ⊧ s ≮ t
  _nleq :: Rule -> Formula, -- A ⊧ s ≰ t
  _weakly_simple :: (String, Int) -> Int -> Formula, -- weak simplicity of ⩾_A, for GWPO, 0-indexed
  _weakly_monotone :: (String, Int) -> Int -> Formula,
  _decode :: Model -> Signature -> Algebra
}

encoder :: Int -> Class -> Encoder
encoder k PNat = Encoder {
  _well_defined = PE.well_defined k,
  _eq = PE.encodeEqA k,
  _geq = PE.encodeGeqA k,
  _gt = PE.encodeGtA k,
  _nlt = PE.encodeGeqA k,
  _nleq = PE.encodeGtA k,
  _weakly_simple = PE.weakly_simple k,
  _weakly_monotone = PE.weakly_monotone k,
  _decode = d
}
  where
    d m s = PolyNat (PE.decode k m s)
encoder k PNeg = Encoder {
  _well_defined = PE.well_defined_negint k,
  _eq = PE.encodeEqA k,
  _geq = PE.encodeGeqA_negint k,
  _gt = PE.encodeGtA_negint k,
  _nlt = PE.encodeGeqA_negint k,
  _nleq = PE.encodeGtA_negint k,
  _weakly_simple = PE.weakly_simple_negint k,
  _weakly_monotone = PE.weakly_monotone k,
  _decode = d
}
  where
    d m s = PolyNeg (PE.decode k m s)
encoder k Fin = Encoder {
  _well_defined = \_ -> top,
  _eq = FE.eq_A k,
  _geq = FE.geq_A k,
  _gt = FE.gt_A k,
  _nlt = FE.geq_A k,
  _nleq = FE.gt_A k,
  _weakly_simple = FE.weakly_simple k,
  _weakly_monotone = FE.weakly_monotone k,
  _decode = \m -> \s ->  Finite (FE.decode_algebra k m s)
}
