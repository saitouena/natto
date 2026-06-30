module CorewritePair where

import Data.List

import CTRS
import Term
import Rule
import INF
import SMT
import qualified Algebra as A
import qualified GWPO
import qualified CorewriteQuintuple as CRQ

data CorewritePair = Algebra A.Algebra | GWPO GWPO.Parameter

instance Show CorewritePair where
  show (Algebra a) = "co-rewrite pair based on algebra.\n\n" ++ show a
  show (GWPO p) = "co-rewrite pair based on GWPO.\n\n" ++ GWPO.showParam p

data Encoder = Encoder {
  _side_condition :: INFProblem -> Signature -> Formula, 
  _geq :: Rule -> Formula,
  _gt :: Rule -> Formula,
  _decode :: Model -> Signature -> CorewritePair
}

from_algebra_encoder :: A.Encoder -> Encoder
from_algebra_encoder e = Encoder {
  _side_condition = side,
  _geq = A._geq e,
  _gt = A._nleq e,
  _decode = d
}
  where 
    d m s = Algebra (A._decode e m s)
    side _ sig = conj (A._well_defined e sig : [ A._weakly_monotone e fn i | fn@(_, n) <- sig, i <- [0..(n-1)] ])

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
  out <- sat "z3" f
  case out of
    Just model -> return (Just (_decode e model sig))
    Nothing -> return Nothing
  where
    f = conj [
        _side_condition e p sig, 
        _gt e (t, s),
        conj [
          disj (_geq e rl : [ _gt e (v, u) | (u, v) <- phi ])
          | (phi, rl) <- ctrs 
        ]
      ]
    sig = union (Rule.signatureOf q) (CTRS.signatureOf ctrs)
solve (Oriented (_, _)) _ = error "assumes exactly one query (try tupling)"
solve (Join _) _ = error "join CTRS is not supported"
solve (SemiEquational _) _ = error "semi-equational CTRS is not supported"
 