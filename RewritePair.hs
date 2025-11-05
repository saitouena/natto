module RewritePair where

import Term
import Rule
import INF
import SMT
import qualified Algebra as A

data RewritePair = Algebra A.Algebra

data Encoder = Encoder {
  _side_condition :: INFProblem -> Signature -> Formula, 
  _geq :: Rule -> Formula,
  _gt :: Rule -> Formula,
  _decode :: Model -> Signature -> RewritePair
}

from_algebra_encoder :: A.Encoder -> Encoder
from_algebra_encoder e = Encoder {
  _side_condition = A._side_condition e,
  _geq = A._geq e,
  _gt = A._gt e,
  _decode = d
}
  where 
    d m s = Algebra (A._decode e m s)
