module PolynomialEncoding where

import Term
import Rule
import SMT
import qualified Polynomial as P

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
                        | (i,ti) <- zip [0..] ts ])

coefficient :: Int -> String -> Term -> Exp
coefficient _ x (V y)
  | x == y    = Val 1
  | otherwise = Val 0
coefficient k x (F f ts) =
  SMT.plus [ times01 (varFi k f i) (coefficient k x ti) | (i, ti) <- zip [0..] ts ]

-- s =_A t
encodeEqA :: Int -> Rule -> Formula
encodeEqA k rule@(l, r) =
  conj (SMT.eq (constantPart k l) (constantPart k r) :
        [ SMT.eq (coefficient k x l) (coefficient k x r) | x <- Rule.variables rule ])

-- s >=_A t
encodeGeqA :: Int -> Rule -> Formula
encodeGeqA k rule@(l, r) =
  conj (SMT.geq (constantPart k l) (constantPart k r) :
        [ SMT.geq (coefficient k x l) (coefficient k x r) 
        | x <- Rule.variables rule ])

-- s >=_A t on negative integers
encodeGeqA_negint :: Int -> Rule -> Formula
encodeGeqA_negint k rule@(l, r) =
  conj (SMT.geq (constantPart k l) (constantPart k r) :
        [ SMT.geq (coefficient k x r) (coefficient k x l) 
        | x <- Rule.variables rule ])

-- s >_A t
encodeGtA :: Int -> Rule -> Formula
encodeGtA k rule@(l, r) =
  conj (SMT.gt (constantPart k l) (constantPart k r) :
        [ SMT.geq (coefficient k x l) (coefficient k x r) 
        | x <- Rule.variables rule ])

-- s >_A t
encodeGtA_negint :: Int -> Rule -> Formula
encodeGtA_negint k rule@(l, r) =
  conj (SMT.gt (constantPart k l) (constantPart k r) :
        [ SMT.geq (coefficient k x r) (coefficient k x l) 
        | x <- Rule.variables rule ])

well_defined :: Int -> Signature -> Formula
well_defined k sig =
  conj [ SMT.geq (varF0 k f) (Val 0) | (f, _) <- sig ]

well_defined_negint :: Int -> Signature -> Formula
well_defined_negint k sig =
  conj [ SMT.geq (Val 0) (varF0 k f) | (f, _) <- sig ]

weakly_simple :: Int -> (String, Int) -> Int -> Formula
weakly_simple k (f, _) i = varFi k f i

weakly_simple_negint :: Int -> (String, Int) -> Int -> Formula
weakly_simple_negint k (f, n) i =
  conj [ eq (varF0 k f) (Val 0),
         conj [ neg (varFi k f j) | j <- [0..(n-1)], j /= i ] ]

weakly_monotone :: Int -> (String, Int) -> Int -> Formula
weakly_monotone _ _ _ = top

-- Decoding functions

decodeInterpretation :: Int -> String -> Int -> Model -> P.Interpretation
decodeInterpretation k f n model = (f, (f0, fs))
  where 
    f0 = evalExp model (varF0 k f)
    fs = [ if evalFormula model (varFi k f i) then 1 else 0 | i <- [0 .. (n-1)] ]

decode :: Int -> Model -> Signature  -> P.Algebra
decode k m sig  =
  [ decodeInterpretation k f n m | (f, n) <- sig ]
