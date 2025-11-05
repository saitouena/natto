module RewriteTriple where

import Term
import Rule
import INF
import SMT
import qualified Algebra as A

-- (⩾, ⊒, ⊐)
data RewriteTriple = Algebra A.Algebra

data Encoder = Encoder {
  _side_condition :: INFProblem -> Signature -> Formula, -- first TRS to be strictly oriented, second weakly
  _geq' :: Rule -> Formula, -- ⩾
  _geq :: Rule -> Formula, -- ⊒
  _gt :: Rule -> Formula, -- ⊐
  _weakly_simple :: (String, Int) -> Int -> Formula, -- weak simplicity of ⊒, for GWPO, 0-indexed
  _decode :: Model -> Signature -> RewriteTriple
}

from_algebra :: A.Encoder -> Encoder
from_algebra e = Encoder {
  _side_condition = A._side_condition e,
  _geq' = A._geq e,
  _geq = A._geq e,
  _gt = A._gt e,
  _weakly_simple = A._weakly_simple e,
  _decode = d
}
  where 
    d m s = Algebra (A._decode e m s)

-- incorporate marking (⩾_A, ⩾#_A, >#_A)
from_algebra' :: A.Encoder -> Encoder
from_algebra' e = Encoder {
  _side_condition = side,
  _geq' = A._geq e,
  _geq = geq,
  _gt = gt,
  _weakly_simple = bot,
  _decode = d
}
  where 
    d m s = Algebra (A._decode e m (sigext s))
    bot _ _ = bottom
    sigext sig = sig ++ [ (f ++ "#", n) | (f, n) <- sig ]
    side p sig = A._side_condition e p (sigext sig)
    geq (s@(F _ _), t@(F _ _)) = A._geq e (sharp s, sharp t)
    geq _ = error "geq (from_algebra'): not applicable to variables"
    gt (s@(F _ _), t@(F _ _)) = A._gt e (sharp s, sharp t) 
    gt _ = error "gt (from_algebra'): not applicable to variables"
