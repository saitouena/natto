module GWPO where

import Data.List

import Term
import Rule
import SMT
import qualified CorewriteQuintuple as CRQ
import qualified Status
import qualified INF

-- variables for (efficient) encoding

-- partial status (no collapsing, no permutation) 
-- (i is 0-indexed)
varStatus :: Int -> String -> Int -> SMT.Formula
varStatus k f i = SMT.FVar ("G0_" ++ show k ++ "_" ++ f ++ "_" ++ show i) 

varGeq' :: Bool -> Int -> Rule -> SMT.Formula
varGeq' True k (s, t) = SMT.FVar ("G1_" ++ show k ++ "_" ++ show s ++ "_" ++ show t)
varGeq' False k (s, t) = SMT.FVar ("C1_" ++ show k ++ "_" ++ show s ++ "_" ++ show t)

varGt' :: Bool -> Int -> Rule -> SMT.Formula
varGt' True k (s, t) = SMT.FVar ("G2_" ++ show k ++ "_" ++ show s ++ "_" ++ show t)
varGt' False k (s, t) = SMT.FVar ("C2_" ++ show k ++ "_" ++ show s ++ "_" ++ show t)

varLexGeq :: Bool -> Int -> Rule -> Int -> Int -> SMT.Formula
varLexGeq True rp_id (s, t) k l =
  SMT.FVar ("G3_" ++ show rp_id ++ "_" ++ show s ++ "_" ++ show t ++ "_" ++ show k ++ "_" ++ show l)
varLexGeq False rp_id (s, t) k l =
  SMT.FVar ("C3_" ++ show rp_id ++ "_" ++ show s ++ "_" ++ show t ++ "_" ++ show k ++ "_" ++ show l)

varLexGt :: Bool -> Int -> Rule -> Int -> Int -> SMT.Formula
varLexGt True rp_id (s, t) k l =
  SMT.FVar ("G4_" ++ show rp_id ++ "_" ++ show s ++ "_" ++ show t ++ "_" ++ show k ++ "_" ++ show l )
varLexGt False rp_id (s, t) k l =
  SMT.FVar ("C4_" ++ show rp_id ++ "_" ++ show s ++ "_" ++ show t ++ "_" ++ show k ++ "_" ++ show l )

-- wrappers for co-rewrite quintuple.
geq_crq :: Bool -> CRQ.Encoder -> Rule -> Formula 
geq_crq True e = CRQ._geq e
geq_crq False e = CRQ._cogeq e

gt_crq :: Bool -> CRQ.Encoder -> Rule -> Formula 
gt_crq True e = CRQ._gt e
gt_crq False e = CRQ._cogt e

-- encoding of GWPO

sub :: Bool -> Int -> Rule -> Formula
sub b k (F f ss, t) =
  SMT.disj [ SMT.conj [ varStatus k f i, varGeq' b k (si, t) ] | (si, i) <- zip ss [0..] ]
sub _ _ _ = SMT.bottom

args :: Bool -> Int -> Rule -> Formula
args b k (s@(F _ _), F g ts) =
  SMT.conj [ SMT.implies (varStatus k g j) (varGt' b k (s, tj)) | (tj, j) <- zip ts [0..] ]
args _ _ _ = SMT.bottom

lexGeq :: Bool -> Int -> [CRQ.Encoder] -> Rule -> Formula
lexGeq b rp_id [] rl@(F _ _, F _ _) = varLexGeq b rp_id rl 0 0
lexGeq b rp_id (rp : rps) rl@(F _ _, F _ _) =
  disj [ gt_crq b rp rl, conj [ geq_crq b rp rl, lexGeq b rp_id rps rl  ] ]
lexGeq _ _ _ _ = SMT.bottom

lexGeq' :: Bool -> Int -> Rule -> Int -> Int -> Formula
lexGeq' b rp_id rl@(F f ss, F g ts) k l
  | k == m || l == n = conj [ neg (varStatus rp_id g j) | j <- [l..(n-1)] ]
  | otherwise =
      SMT.disj [
        SMT.conj [
          varStatus rp_id f k,
          varStatus rp_id g l,
          SMT.disj [
            varGt' b rp_id (ss !! k, ts !! l),
            SMT.conj [ varGeq' b rp_id (ss !! k, ts !! l), varLexGeq b rp_id rl (k+1) (l+1) ]
          ]
        ],
        SMT.conj [
          neg (varStatus rp_id f k),
          varLexGeq b rp_id rl (k + 1) l
        ],
        SMT.conj [
          neg (varStatus rp_id g l),
          varLexGeq b rp_id rl k (l + 1)
        ]
      ]
  where
    m = length ss
    n = length ts
lexGeq' _ _ _ _ _ = error "lexGeq': undefined case"

lexGt :: Bool -> Int -> [CRQ.Encoder] -> Rule -> Formula
lexGt b rp_id [] rl@(F _ _, F _ _) = varLexGt b rp_id rl 0 0
lexGt b rp_id (rp : rps) rl@(F _ _, F _ _) =
  disj [ gt_crq b rp rl, conj [ geq_crq b rp rl, lexGt b rp_id rps rl  ] ]
lexGt _ _ _ _ = SMT.bottom

lexGt' :: Bool -> Int -> Rule -> Int -> Int -> Formula
lexGt' b rp_id rl@(F f ss, F g ts) k l
  | k == m || l == n = disj [ varStatus rp_id f i | i <- [k..(m-1)] ]
  | otherwise =
      SMT.disj [
        SMT.conj [
          varStatus rp_id f k,
          varStatus rp_id g l,
          SMT.disj [
            varGt' b rp_id (ss !! k, ts !! l),
            SMT.conj [ varGeq' b rp_id (ss !! k, ts !! l), varLexGt b rp_id rl (k+1) (l+1) ]
          ]
        ],
        SMT.conj [
          neg (varStatus rp_id f k),
          varLexGt b rp_id rl (k + 1) l
        ],
        SMT.conj [
          neg (varStatus rp_id g l),
          varLexGt b rp_id rl k (l + 1)
        ]
      ]
  where
    m = length ss
    n = length ts
lexGt' _ _ _ _ _ = error "lexGt': undefined case"

-- >=_gwpo
geq' :: Bool -> Int -> CRQ.Encoder -> [CRQ.Encoder] -> Rule -> Formula
geq' _ _ _ _ (s, t)
  | s == t = top
geq' b k rp1 rp2 rl =
  SMT.disj [
    gt_crq b rp1 rl,
    SMT.conj [
      geq_crq b rp1 rl,
      SMT.disj [
        sub b k rl, 
        SMT.conj [
          args b k rl,
          lexGeq b k rp2 rl
        ]
      ]
    ]
  ]

-- >_gwpo
gt' :: Bool -> Int -> CRQ.Encoder -> [CRQ.Encoder] -> Rule -> Formula
gt' b k rp1 rp2 rl =
  SMT.disj [ gt_crq b rp1 rl,
    SMT.conj [ geq_crq b rp1 rl,
      SMT.disj [ sub b k rl, 
        SMT.conj [ args b k rl, lexGt b k rp2 rl ] ] ] ]

-- >=_mgwpo
geq :: Int -> CRQ.Encoder -> [CRQ.Encoder] -> Rule -> Formula
geq k rp1 rp2 rl = conj (varGeq' True k rl : CRQ._geq' rp1 rl : [ CRQ._geq' rp rl | rp <- rp2 ])

-- >_cogwpo
cogt :: Int -> Rule -> Formula
cogt k rl = varGt' False k rl

side_condition :: Int -> CRQ.Encoder -> [CRQ.Encoder] -> INF.INFProblem -> Signature -> Formula
side_condition rp_id rp1 rp2 p@(INF.Oriented (ctrs, qs)) sig = conj $
  [ CRQ._side_condition rp1 p sig ] ++
  [ CRQ._side_condition rp p sig | rp <- rp2 ] ++
  [ implies (varStatus rp_id f i) (CRQ._weakly_simple rp1 fn i) | fn@(f, n) <- sig, i <- [0..(n-1)] ] ++ 
  [ conj [
      implies (varGeq' b rp_id rl) (GWPO.geq' b rp_id rp1 rp2 rl),
      implies (varGt' b rp_id rl) (GWPO.gt' b rp_id rp1 rp2 rl)
    ]
    | rl <- possible, b <- [True, False]
  ] ++
  [ conj [
      implies (varLexGeq b rp_id rl i j) (lexGeq' b rp_id rl i j),
      implies (varLexGt b rp_id rl i j) (lexGt' b rp_id rl i j)
    ]
    | rl@(F _ ss, F _ ts) <- possible, i <- [0..(length ss)], j <- [0..(length ts)], b <- [True, False]
  ]
  where
    collapse (cs, rl) = rl : [ (t, s) | (s, t) <- cs ] -- atoms must be flipped!
    qs' = [ (t, s) | (s, t) <- qs ] -- the same as above
    possible = nub [ (s', t') | (lhs, rhs) <- qs' ++ (concatMap collapse ctrs),
                                s' <- subterms lhs,
                                t' <- subterms rhs ]
side_condition _ _ _ _ _ = error "assumes oriented CTRS"

type Parameter = (CRQ.CorewriteQuintuple, [CRQ.CorewriteQuintuple], Status.Status)

showParam :: Parameter -> String
showParam (rp1, rps, st) =
  "GWPO:\n" ++ 
  "co-rewrite quintuple 1:\n" ++ show rp1 ++
  intercalate "\n" [ "co-rewrite quintuple 2-" ++ show i ++ "\n" ++ show rp | (i, rp) <- zip [(1::Int)..] rps ] ++ 
  Status.showStatus st

decodeAF :: Int -> (String, Int) -> Model -> [Bool]
decodeAF k (f, n) m = 
  [ evalFormula m (varStatus k f i) | i <- [0..(n-1)] ]

decodeArgumentFiltering :: Int -> Signature -> Model -> Status.Status
decodeArgumentFiltering k sig model =
  [ (f, decodeAF k (f, n) model) | (f, n) <- sig ]

decode :: Int -> CRQ.Encoder -> [CRQ.Encoder] -> Model -> Signature -> Parameter
decode k rp rps m sig = (CRQ._decode rp m sig, os, decodeArgumentFiltering k sig m)
  where
    os = [ CRQ._decode rpi m sig | rpi <- rps ]
