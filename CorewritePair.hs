module CorewritePair where

import Data.List

import CTRS
import Term
import Rule
import INF
import qualified SMT
import qualified Algebra as A
import qualified GWPO
import qualified CorewriteQuintuple as CRQ

data CorewritePair = Algebra A.Algebra | Model A.Algebra | GWPO GWPO.Parameter

data Class = AlgebraC A.Class | ModelC A.Class | GWPOC CRQ.Class [CRQ.Class]

instance Show CorewritePair where
  show (Algebra a) = "co-rewrite pair (⩾A, >A) based on following algebra A.\n\n" ++ show a
  show (Model a) = "co-rewrite pair (=A ∩ ⩾A#, >A#) based on following algebra A.\n\n" ++ show a
  show (GWPO p) = "co-rewrite pair based on GWPO.\n\n" ++ GWPO.showParam p

data Encoder = Encoder {
  _side_condition :: INFProblem -> Signature -> SMT.Formula, 
  _geq :: Rule -> SMT.Formula,
  _gt :: Rule -> SMT.Formula,
  _decode :: SMT.Model -> Signature -> CorewritePair
}

encoder :: Class -> Encoder
encoder (AlgebraC c) = from_algebra_encoder (A.encoder 0 c)
encoder (ModelC c) = via_model (A.encoder 0 c)
encoder (GWPOC c cs) = gwpo 0 (CRQ.encoder 1 c) [ CRQ.encoder k c' | (k, c') <- zip [2..] cs ]

from_algebra_encoder :: A.Encoder -> Encoder
from_algebra_encoder e = Encoder {
  _side_condition = side,
  _geq = A._geq e,
  _gt = A._nleq e,
  _decode = d
}
  where 
    d m s = Algebra (A._decode e m s)
    side _ sig = SMT.conj (A._well_defined e sig : [ A._weakly_monotone e fn i | fn@(_, n) <- sig, i <- [0..(n-1)] ])

-- (=A ∩ >=A#, >A#)
via_model :: A.Encoder -> Encoder
via_model e = Encoder {
  _side_condition = side,
  _geq = \rl -> SMT.conj [ A._eq e rl, geq rl ],
  _gt = gt,
  _decode = d
}
  where 
    d m s = Model (A._decode e m (sigext s))
    sigext sig = sig ++ [ (f ++ "#", n) | (f, n) <- sig ]
    side _ sig = A._well_defined e (sigext sig)
    geq (s@(F _ _), t@(F _ _)) = A._geq e (sharp s, sharp t)
    geq _ = SMT.bottom
    gt (s@(F _ _), t@(F _ _)) = A._gt e (sharp s, sharp t) 
    gt _ = SMT.bottom

gwpo :: Int -> CRQ.Encoder -> [CRQ.Encoder] -> Encoder
gwpo k rp1 rps =  Encoder {
  _side_condition = GWPO.side_condition k rp1 rps,
  _geq = GWPO.geq k rp1 rps,
  _gt = GWPO.cogt k,
  _decode = d
}
  where 
    d m s = GWPO (GWPO.decode k rp1 rps m s)

solve :: INFProblem -> Encoder -> IO (Maybe CorewritePair)
solve p@(Oriented (ctrs, [q@(s, t)])) e = do
  out <- SMT.sat "z3" f
  case out of
    Just model -> return (Just (_decode e model sig))
    Nothing -> return Nothing
  where
    f = SMT.conj [
        _side_condition e p sig, 
        _gt e (t, s),
        SMT.conj [
          SMT.disj (_geq e rl : [ _gt e (v, u) | (u, v) <- phi ])
          | (phi, rl) <- ctrs 
        ]
      ]
    sig = union (Rule.signatureOf q) (CTRS.signatureOf ctrs)
solve (Oriented (_, _)) _ = error "assumes exactly one query (try tupling)"
solve (Join _) _ = error "join CTRS is not supported"
solve (SemiEquational _) _ = error "semi-equational CTRS is not supported"
 