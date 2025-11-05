module PolyNat where

import Data.List

import Term
import Rule
import CTRS
import SMT
import Polynomial as P
import INF

-- TODO: move to CTRS?
functions :: CTRS -> (Term, Term) -> [String]
functions ctrs q = union (Rule.functions q) (CTRS.functions ctrs)

geq :: Polynomial -> Polynomial -> Bool
geq v1 v2 = all p (union (P.variables v1) (P.variables v2))
  where
    p x = P.coefficient x v1 >= P.coefficient x v2
 
gt :: Polynomial -> Polynomial -> Bool
gt v1 v2 = all p (union (P.variables v1) (P.variables v2))
  where
    p "" = P.coefficient "" v1 >  P.coefficient "" v2
    p x  = P.coefficient x  v1 >= P.coefficient x  v2

-- >=_A
geqA :: Algebra -> Term -> Term -> Bool
geqA a l r = PolyNat.geq (interpret a l) (interpret a r)

-- >_A
gtA :: Algebra -> Term -> Term -> Bool
gtA a l r = PolyNat.gt (interpret a l) (interpret a r)

-- Encoding functions.
-- takes unique id in the first argument to avoid collision in encoding.

varF0 :: Int -> String -> Exp
varF0 k f = Var ("a0_" ++ f ++ "_" ++ show k) 

-- 0-indexed
varFi :: Int -> String -> Int -> Formula
varFi k f i = FVar ("a_" ++ show i ++ "_" ++ f ++ "_" ++ show k) 

constantPart :: Int -> Term -> Exp
constantPart _ (V _)    = Val 0
constantPart k (F f ts) =
  SMT.plus (varF0 k f : [ times01 (varFi k f i) (constantPart k ti)
                      | (i,ti) <- zip [1..] ts ])

coefficient :: Int -> String -> Term -> Exp
coefficient _ x (V y)
  | x == y    = Val 1
  | otherwise = Val 0
coefficient k x (F f ts) =
  SMT.plus [ times01 (varFi k f i) (PolyNat.coefficient k x ti) | (i, ti) <- zip [1..] ts ]

-- s >=_A t
encodeGeqA :: Int -> Rule -> Formula
encodeGeqA k rule@(l, r) =
  conj (SMT.geq (constantPart k l) (constantPart k r) :
        [ SMT.geq (PolyNat.coefficient k x l) (PolyNat.coefficient k x r) 
        | x <- Rule.variables rule ])

-- s >_A t
encodeGtA :: Int -> Rule -> Formula
encodeGtA k rule@(l, r) =
  conj (SMT.gt (constantPart k l) (constantPart k r) :
        [ SMT.geq (PolyNat.coefficient k x l) (PolyNat.coefficient k x r) 
        | x <- Rule.variables rule ])

side_condition :: Int -> INF.INFProblem -> Signature -> Formula
side_condition k _ sig =
  conj [ SMT.geq (varF0 k f) (Val 0) | (f, _) <- sig ]

weakly_simple :: Int -> (String, Int) -> Int -> Formula
weakly_simple k (f, _) i = varFi k f i

-- Decoding functions

decodeInterpretation :: Int -> String -> Int -> Model -> P.Interpretation
decodeInterpretation k f n model = (f, (f0, fs))
  where 
    f0 = evalExp model (varF0 k f)
    fs = [ if evalFormula model (varFi k f i) then 1 else 0 | i <- [0 .. (n-1)] ]

decode :: Int -> Model -> Signature  -> P.Algebra
decode k m sig  =
  [ decodeInterpretation k f n m | (f, n) <- sig ]
