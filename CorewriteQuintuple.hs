module CorewriteQuintuple where

import Term
import Rule
import INF
import qualified SMT
import qualified Algebra as A
import qualified Precedence as P

data CorewriteQuintuple =
  Algebra A.Algebra |
  Marked A.Algebra |
  Model A.Algebra |
  Trivial |
  Precedence P.Precedence

data Class = AlgebraC A.Class
            | MarkedC A.Class
            | ModelC A.Class
            | TrivialC
            | PrecedenceC

instance Show CorewriteQuintuple where
  show (Algebra a) =
    "co-rewrite quintuple (⩾A, ⩾A, >A, ⩾A, >A) induced by following algebra A.\n\n" ++
    show a
  show (Marked a) =
    "co-rewrite quintuple (⩾A, ⩾A#, >A#, ⩾A#, >A#) induced by following algebra A.\n\n" ++
    show a
  show (Model a) =
    "model based co-rewrite quintuple (=A, ⩾A#, >A#, ⩾A#, >A#) induced by following algebra A.\n\n" ++
    show a
  show Trivial = "trivial (neutral) co-rewrite quintuple.\n\n"
  show (Precedence p) = "co-rewrite quintuple induced by the following precedence:\n" ++ P.showPrecedence p

data Encoder = Encoder {
  _side_condition :: INFProblem -> Signature -> SMT.Formula,
  _geq' :: Rule -> SMT.Formula, -- ⩾
  _geq :: Rule -> SMT.Formula, -- ⊒
  _gt :: Rule -> SMT.Formula, -- ⊐
  _cogeq :: Rule -> SMT.Formula,
  _cogt :: Rule -> SMT.Formula,
  _weakly_simple :: (String, Int) -> Int -> SMT.Formula, -- weak simplicity of ⊒, for GWPO, 0-indexed
  _decode :: SMT.Model -> Signature -> CorewriteQuintuple
}

encoder :: Int -> Class -> Encoder
encoder k (AlgebraC c) = from_algebra (A.encoder k c)
encoder k (MarkedC c) = from_algebra' (A.encoder k c)
encoder k (ModelC c) = model (A.encoder k c)
encoder _ TrivialC = trivial
encoder k PrecedenceC = prec k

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

prec :: Int -> Encoder
prec k = Encoder {
  _side_condition = side,
  _geq' = const SMT.top,
  _geq = P.geq k,
  _gt = P.gt k,
  _cogeq = P.cogeq k,
  _cogt = P.cogt k,
  _weakly_simple = const (const SMT.bottom),
  _decode = d
}
  where
    d m s = Precedence (P.decode k m s)
    side _ sig = P.side_condition k sig

from_algebra :: A.Encoder -> Encoder
from_algebra e = Encoder {
  _side_condition = side,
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
    side _ sig = SMT.conj (A._well_defined e sig : [ A._weakly_monotone e fn i | fn@(_, n) <- sig, i <- [0..(n-1)] ])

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
    d m s = Marked (A._decode e m (sigext s))
    bot _ _ = SMT.bottom
    sigext sig = sig ++ [ (f ++ "#", n) | (f, n) <- sig ]
    side _ sig = SMT.conj (A._well_defined e (sigext sig) : [ A._weakly_monotone e fn i | fn@(_, n) <- sigext sig, i <- [0..(n-1)] ])
    geq (s@(F _ _), t@(F _ _)) = A._geq e (sharp s, sharp t)
    geq _ = error "geq (from_algebra'): not applicable to variables"
    gt (s@(F _ _), t@(F _ _)) = A._gt e (sharp s, sharp t) 
    gt _ = error "gt (from_algebra'): not applicable to variables"
    nlt (s@(F _ _), t@(F _ _)) = A._nlt e (sharp s, sharp t)
    nlt _ = error "nlt (from_algebra'): not applicable to variables"
    nleq (s@(F _ _), t@(F _ _)) = A._nleq e (sharp s, sharp t) 
    nleq _ = error "nleq (from_algebra'): not applicable to variables"

-- (=A, >=A#, >A#, >=A#, >A#)
model :: A.Encoder -> Encoder
model e = Encoder {
  _side_condition = side,
  _geq' = A._eq e,
  _geq = geq,
  _gt = gt,
  _cogeq = geq,
  _cogt = gt,
  _weakly_simple = bot,
  _decode = d
}
  where 
    d m s = Model (A._decode e m (sigext s))
    bot _ _ = SMT.bottom
    sigext sig = sig ++ [ (f ++ "#", n) | (f, n) <- sig ]
    side _ sig = A._well_defined e (sigext sig)
    geq (s@(F _ _), t@(F _ _)) = A._geq e (sharp s, sharp t)
    geq _ = error "geq (from_algebra'): not applicable to variables"
    gt (s@(F _ _), t@(F _ _)) = A._gt e (sharp s, sharp t) 
    gt _ = error "gt (from_algebra'): not applicable to variables"
