module FiniteLinearEncoding where

import Term
import Rule
import SMT
import qualified Data.Map as Map
import qualified FiniteLinear as FL

-- Encoding functions.
-- takes unique id in the first argument to avoid collision in encoding.

-- we only consider interpretations of the form
-- f(x1,...,xn) = f_0 + f_1 x_1 + ... + f_n x_n (modulo p)
-- where f1,...,fn are either 0 or 1.

-- interpretation of a term
type Interpretation = (Exp, Map.Map String Exp) -- (f0, {x1 -> f1, ..., xn -> fn})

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

interpret :: Int -> Term -> Interpretation
interpret k t = (constantPart k t, Map.fromList [(x, coefficient k x t) | x <- Term.variables t])

eqMod :: Int -> Exp -> Exp -> Formula
eqMod p e1 e2 = SMT.eq (SMT.mod e1 p) (SMT.mod e2 p)

geqMod :: Int -> Exp -> Exp -> Formula
geqMod p e1 e2 = SMT.geq (SMT.mod e1 p) (SMT.mod e2 p)

gtMod :: Int -> Exp -> Exp -> Formula
gtMod p e1 e2 = SMT.gt (SMT.mod e1 p) (SMT.mod e2 p)

constant :: Int -> Interpretation -> Formula
constant p (_, m) = conj [ eqMod p f (Val 0) | f <- Map.elems m ]

-- s =_A t
encodeEqA :: Int -> Int -> Rule -> Formula
encodeEqA k p rule@(l, r) =
  conj (eqMod p (constantPart k l) (constantPart k r) :
        [ eqMod p (coefficient k x l) (coefficient k x r) | x <- Rule.variables rule ])

-- s >=_A t
encodeGeqA :: Int -> Int -> Rule -> Formula
encodeGeqA k p rule@(l, r) =
  disj [
    encodeEqA k p rule, --- can be optimized by reusing il and ir (worth it?)
    conj [ constant p il, eqMod p cl (Val (p-1)) ],
    conj [ constant p ir, eqMod p cr (Val 0) ],
    conj [ constant p il, constant p ir, geqMod p cl cr ]
  ]
  where
    il@(cl, _) = interpret k l
    ir@(cr, _) = interpret k r

-- s >_A t
encodeGtA :: Int -> Int -> Rule -> Formula
encodeGtA k p (l, r) = conj [ constant p il, constant p ir, gtMod p cl cr ]
  where
    il@(cl, _) = interpret k l
    ir@(cr, _) = interpret k r

-- NOTE: could be top
well_defined :: Int -> Int -> Signature -> Formula
well_defined k p sig = conj [
  conj [ SMT.geq (Val (p - 1))(varF0 k f), SMT.geq (varF0 k f) (Val 0) ]
  | (f, _) <- sig ]

weakly_simple :: Int -> (String, Int) -> Int -> Formula
weakly_simple _ _ _ = bottom

weakly_monotone :: Int -> (String, Int) -> Int -> Formula
weakly_monotone _ _ _ = bottom

-- Decoding functions

decodeInterpretation :: Int -> String -> Int -> Model -> FL.Interpretation
decodeInterpretation k f n model = (f, (f0, fs))
  where 
    f0 = evalExp model (varF0 k f)
    fs = [ if evalFormula model (varFi k f i) then 1 else 0 | i <- [0 .. (n-1)] ]

decode :: Int -> Int -> Model -> Signature  -> FL.Algebra
decode k p m sig  =
  (p, [ decodeInterpretation k f n m | (f, n) <- sig ])
