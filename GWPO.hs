module GWPO where

import Data.List

import Term
import Rule
import SMT
import qualified RewriteTriple as RT
import qualified Status
import qualified INF

-- variables for (efficient) encoding

-- partial status (no collapsing, no permutation) 
-- (i is 0-indexed)
varStatus :: Int -> String -> Int -> SMT.Formula
varStatus k f i = SMT.FVar ("G0_" ++ show k ++ "_" ++ f ++ "_" ++ show i) 

varGeq' :: Int -> Rule -> SMT.Formula
varGeq' k (s, t) = SMT.FVar ("G1_" ++ show k ++ "_" ++ show s ++ "_" ++ show t)

varGt' :: Int -> Rule -> SMT.Formula
varGt' k (s, t) = SMT.FVar ("G2_" ++ show k ++ "_" ++ show s ++ "_" ++ show t)

varLexGeq :: Int -> Rule -> Int -> Int -> SMT.Formula
varLexGeq rp_id (s, t) k l =
  SMT.FVar ("G3_" ++ show rp_id ++ "_" ++ show s ++ "_" ++ show t ++ "_" ++ show k ++ "_" ++ show l)

varLexGt :: Int -> Rule -> Int -> Int -> SMT.Formula
varLexGt rp_id (s, t) k l =
  SMT.FVar ("G4_" ++ show rp_id ++ "_" ++ show s ++ "_" ++ show t ++ "_" ++ show k ++ "_" ++ show l )

-- encoding of GWPO

sub :: Int -> Rule -> Formula
sub k (F f ss, t) =
  SMT.disj [ SMT.conj [ varStatus k f i, varGeq' k (si, t) ] | (si, i) <- zip ss [0..] ]
sub _ _ = SMT.bottom

args :: Int -> Rule -> Formula
args k (s@(F _ _), F g ts) =
  SMT.conj [ SMT.implies (varStatus k g j) (varGt' k (s, tj)) | (tj, j) <- zip ts [0..] ]
args _ _ = SMT.bottom

lexGeq :: Int -> [RT.Encoder] -> Rule -> Formula
lexGeq rp_id [] rl@(F _ _, F _ _) = varLexGeq rp_id rl 0 0
lexGeq rp_id (rp : rps) rl@(F _ _, F _ _) =
  disj [ RT._gt rp rl, conj [ RT._geq rp rl, lexGeq rp_id rps rl  ] ]
lexGeq _ _ _ = SMT.bottom

lexGeq' :: Int -> Rule -> Int -> Int -> Formula
lexGeq' rp_id rl@(F f ss, F g ts) k l
  | k == m || l == n = conj [ neg (varStatus rp_id g j) | j <- [l..(n-1)] ]
  | otherwise =
      SMT.disj [
        SMT.conj [
          varStatus rp_id f k,
          varStatus rp_id g l,
          SMT.disj [
            varGt' rp_id (ss !! k, ts !! l),
            SMT.conj [ varGeq' rp_id (ss !! k, ts !! l), varLexGeq rp_id rl (k+1) (l+1) ]
          ]
        ],
        SMT.conj [
          neg (varStatus rp_id f k),
          varLexGeq rp_id rl (k + 1) l
        ],
        SMT.conj [
          neg (varStatus rp_id g l),
          varLexGeq rp_id rl k (l + 1)
        ]
      ]
  where
    m = length ss
    n = length ts
lexGeq' _ _ _ _ = error "lexGeq': undefined case"

lexGt :: Int -> [RT.Encoder] -> Rule -> Formula
lexGt rp_id [] rl@(F _ _, F _ _) = varLexGt rp_id rl 0 0
lexGt rp_id (rp : rps) rl@(F _ _, F _ _) =
  disj [ RT._gt rp rl, conj [ RT._geq rp rl, lexGt rp_id rps rl  ] ]
lexGt _ _ _ = SMT.bottom

lexGt' :: Int -> Rule -> Int -> Int -> Formula
lexGt' rp_id rl@(F f ss, F g ts) k l
  | k == m || l == n = disj [ varStatus rp_id f i | i <- [k..(m-1)] ]
  | otherwise =
      SMT.disj [
        SMT.conj [
          varStatus rp_id f k,
          varStatus rp_id g l,
          SMT.disj [
            varGt' rp_id (ss !! k, ts !! l),
            SMT.conj [ varGeq' rp_id (ss !! k, ts !! l), varLexGt rp_id rl (k+1) (l+1) ]
          ]
        ],
        SMT.conj [
          neg (varStatus rp_id f k),
          varLexGt rp_id rl (k + 1) l
        ],
        SMT.conj [
          neg (varStatus rp_id g l),
          varLexGt rp_id rl k (l + 1)
        ]
      ]
  where
    m = length ss
    n = length ts
lexGt' _ _ _ _ = error "lexGt': undefined case"

-- >=_gwpo
geq' :: Int -> RT.Encoder -> [RT.Encoder] -> Rule -> Formula
geq' _ _ _ (s, t)
  | s == t = top
geq' k rp1 rp2 rl =
  SMT.disj [
    RT._gt rp1 rl,
    SMT.conj [
      RT._geq rp1 rl,
      SMT.disj [
        sub k rl, 
        SMT.conj [
          args k rl,
          lexGeq k rp2 rl
        ]
      ]
    ]
  ]

-- >_gwpo
gt' :: Int -> RT.Encoder -> [RT.Encoder] -> Rule -> Formula
gt' k rp1 rp2 rl =
  SMT.disj [ RT._gt rp1 rl,
    SMT.conj [ RT._geq rp1 rl,
      SMT.disj [ sub k rl, 
        SMT.conj [ args k rl, lexGt k rp2 rl ] ] ] ]

-- >=_mgwpo
geq :: Int -> RT.Encoder -> [RT.Encoder] -> Rule -> Formula
geq k rp1 rp2 rl = conj (varGeq' k rl : RT._geq' rp1 rl : [ RT._geq' rp rl | rp <- rp2 ])

side_condition :: Int -> RT.Encoder -> [RT.Encoder] -> INF.INFProblem -> Signature -> Formula
side_condition rp_id rp1 rp2 p@(INF.Oriented (ctrs, qs)) sig = conj $
  [ RT._side_condition rp1 p sig ] ++
  [ RT._side_condition rp p sig | rp <- rp2 ] ++
  [ implies (varStatus rp_id f i) (RT._weakly_simple rp1 fn i) | fn@(f, n) <- sig, i <- [0..(n-1)] ] ++ 
  [ implies (varGeq' rp_id rl) (GWPO.geq' rp_id rp1 rp2 rl) | rl <- possible ] ++ 
  [ implies (varGt' rp_id rl) (GWPO.gt' rp_id rp1 rp2 rl) | rl <- possible ] ++
  [ implies (varLexGeq rp_id rl i j) (lexGeq' rp_id rl i j) | rl@(F _ ss, F _ ts) <- possible, i <- [0..(length ss)], j <- [0..(length ts)] ] ++
  [ implies (varLexGt rp_id rl i j) (lexGt' rp_id rl i j) | rl@(F _ ss, F _ ts) <- possible, i <- [0..(length ss)], j <- [0..(length ts)] ]
  where
    collapse (cs, rl) = rl : cs
    qs' = [ (t, s) | (s, t) <- qs ] -- flip
    possible = nub [ (s', t') | (lhs, rhs) <- qs' ++ (concatMap collapse ctrs),
                                s' <- subterms lhs,
                                t' <- subterms rhs ]
side_condition _ _ _ _ _ = error "assumes oriented CTRS"

type Parameter = (RT.RewriteTriple, [RT.RewriteTriple], Status.Status)

showParam :: Parameter -> String
showParam (rp1, rps, st) =
  "GWPO:\n" ++ 
  "reduction triple 1:\n" ++ show rp1 ++
  intercalate "\n" [ "reduction triple 2-" ++ show i ++ "\n" ++ show rp | (i, rp) <- zip [(1::Int)..] rps ] ++ 
  Status.showStatus st

decodeAF :: Int -> (String, Int) -> Model -> [Bool]
decodeAF k (f, n) m = 
  [ evalFormula m (varStatus k f i) | i <- [0..(n-1)] ]

decodeArgumentFiltering :: Int -> Signature -> Model -> Status.Status
decodeArgumentFiltering k sig model =
  [ (f, decodeAF k (f, n) model) | (f, n) <- sig ]

decode :: Int -> RT.Encoder -> [RT.Encoder] -> Model -> Signature -> Parameter
decode k rp rps m sig = (RT._decode rp m sig, os, decodeArgumentFiltering k sig m)
  where
    os = [ RT._decode rpi m sig | rpi <- rps ]
