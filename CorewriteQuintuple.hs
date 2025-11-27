module CorewriteQuintuple where

import Term
import Rule
import INF
import qualified SMT
import qualified Algebra as A
-- import qualified Precedence as P

data CorewriteQuintuple =
  Algebra A.Algebra |
  Trivial -- |
--  Precedence P.Precedence

instance Show CorewriteQuintuple where
  show (Algebra a) = show a
  show Trivial = "trivial (neutral) co-rewrite quintuple (T x T, T x T, ∅, T x T, ∅).\n\n"
  -- show (Precedence p) = "rewrite triple (T x T, ⊒, ⊐), where (⊒, ⊐) induced by the following precedence:\n" ++ P.showPrecedence p

data Encoder = Encoder {
  _side_condition :: INFProblem -> Signature -> SMT.Formula, -- first TRS to be strictly oriented, second weakly
  _geq' :: Rule -> SMT.Formula, -- ⩾
  _geq :: Rule -> SMT.Formula, -- ⊒
  _gt :: Rule -> SMT.Formula, -- ⊐
  _cogeq :: Rule -> SMT.Formula,
  _cogt :: Rule -> SMT.Formula,
  _weakly_simple :: (String, Int) -> Int -> SMT.Formula, -- weak simplicity of ⊒, for GWPO, 0-indexed
  _decode :: SMT.Model -> Signature -> CorewriteQuintuple
}

trivial :: Encoder
trivial = Encoder {
  _side_condition = const (const SMT.top),
  _geq' = const SMT.top,
  _geq = const SMT.top,
  _gt = const SMT.bottom,
  _cogeq = const SMT.top,
  _cogt = const SMT.bottom,
  _weakly_simple = const (const SMT.top),
  _decode = const (const Trivial)
}

-- prec :: Int -> Encoder
-- prec k = Encoder {
--   _side_condition = const (const SMT.top),
--   _geq' = const SMT.top,
--   _geq = P.geq k,
--   _gt = P.gt k,
--   _weakly_simple = const (const SMT.bottom),
--   _decode = d
-- }
--   where
--     d m s = Precedence (P.decode k m s)

from_algebra :: A.Encoder -> Encoder
from_algebra e = Encoder {
  _side_condition = A._side_condition e,
  _geq' = A._geq e,
  _geq = A._geq e,
  _gt = A._gt e,
  _cogeq = A._nlt e,
  _cogt = A._nleq e,
  _weakly_simple = A._weakly_simple e,
  _decode = d
}
  where 
    d m s = Algebra (A._decode e m s)

-- incorporate marking
from_algebra' :: A.Encoder -> Encoder
from_algebra' e = Encoder {
  _side_condition = side,
  _geq' = A._geq e,
  _geq = geq,
  _gt = gt,
  _cogeq = nlt,
  _cogt = nleq,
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
    nlt (s@(F _ _), t@(F _ _)) = A._nlt e (sharp s, sharp t)
    nlt _ = error "nlt (from_algebra'): not applicable to variables"
    nleq (s@(F _ _), t@(F _ _)) = A._nleq e (sharp s, sharp t) 
    nleq _ = error "nleq (from_algebra'): not applicable to variables"
