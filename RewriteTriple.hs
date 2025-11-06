module RewriteTriple where

import Term
import Rule
import INF
import qualified SMT
import qualified Algebra as A
import qualified Precedence as P

-- (⩾, ⊒, ⊐)
data RewriteTriple = Algebra A.Algebra | Trivial | Precedence P.Precedence

instance Show RewriteTriple where
  show (Algebra a) = show a
  show Trivial = "trivial rewrite triple (T x T, T x T, ∅).\n\n"
  show (Precedence p) = "rewrite triple (T x T, ⊒, ⊐), where (⊒, ⊐) induced by the following precedence:\n" ++ P.showPrecedence p

data Encoder = Encoder {
  _side_condition :: INFProblem -> Signature -> SMT.Formula, -- first TRS to be strictly oriented, second weakly
  _geq' :: Rule -> SMT.Formula, -- ⩾
  _geq :: Rule -> SMT.Formula, -- ⊒
  _gt :: Rule -> SMT.Formula, -- ⊐
  _weakly_simple :: (String, Int) -> Int -> SMT.Formula, -- weak simplicity of ⊒, for GWPO, 0-indexed
  _decode :: SMT.Model -> Signature -> RewriteTriple
}

trivial :: Encoder
trivial = Encoder {
  _side_condition = const (const SMT.top),
  _geq' = const SMT.top,
  _geq = const SMT.top,
  _gt = const SMT.bottom,
  _weakly_simple = const (const SMT.top),
  _decode = const (const Trivial)
}

prec :: Int -> Encoder
prec k = Encoder {
  _side_condition = const (const SMT.top),
  _geq' = const SMT.top,
  _geq = P.geq k,
  _gt = P.gt k,
  _weakly_simple = const (const SMT.bottom),
  _decode = d
}
  where
    d m s = Precedence (P.decode k m s)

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
    bot _ _ = SMT.bottom
    sigext sig = sig ++ [ (f ++ "#", n) | (f, n) <- sig ]
    side p sig = A._side_condition e p (sigext sig)
    geq (s@(F _ _), t@(F _ _)) = A._geq e (sharp s, sharp t)
    geq _ = error "geq (from_algebra'): not applicable to variables"
    gt (s@(F _ _), t@(F _ _)) = A._gt e (sharp s, sharp t) 
    gt _ = error "gt (from_algebra'): not applicable to variables"
