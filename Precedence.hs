module Precedence where

import qualified Data.List as List
import qualified Data.Set as Set

import Term
import Rule
import SMT

type Relation = Set.Set (String, String)
type Precedence = (Relation, Relation) -- order pair (>=, >)

showPrecedence :: Precedence -> String
showPrecedence (w, s) =
  List.intercalate "; " [ f1 ++ " >= " ++ f2 | (f1, f2) <- Set.toList w ] ++ "\n" ++
  List.intercalate "; " [ f1 ++ " > " ++ f2 | (f1, f2) <- Set.toList s ] ++ "\n"

-- encoding

varW :: Int -> String -> String -> Formula
varW k f g = FVar ("W_" ++ show k ++ "_" ++ f ++ "_" ++ g)

varS :: Int -> String -> String -> Formula
varS k f g = FVar ("S_" ++ show k ++ "_" ++ f ++ "_" ++ g)

geq :: Int -> Rule -> Formula
geq k (F f _, F g _) = varW k f g
geq _ (s, t) = error ("geq: should not be called to " ++ show s ++ " and " ++ show t)

gt :: Int -> Rule -> Formula
gt k (F f _, F g _) = varS k f g
gt _ (s, t) = error ("gt: should not be called to " ++ show s ++ " and " ++ show t)

cogeq :: Int -> Rule -> Formula
cogeq k (F f _, F g _) = neg (varS k g f)
cogeq _ (s, t) = error ("cogeq: should not be called to " ++ show s ++ " and " ++ show t)

cogt :: Int -> Rule -> Formula
cogt k (F f _, F g _) = neg (varW k g f)
cogt _ (s, t) = error ("cogt: should not be called to " ++ show s ++ " and " ++ show t)

side_condition :: Int -> Signature -> SMT.Formula
side_condition k sig = conj $
  [ conj [
      implies (conj [varW k f g, varW k g h]) (varW k f h), -- >= is transitive
      implies (conj [varS k f g, varS k g h]) (varS k f h), -- > is transitive
      implies (conj [varW k f g, varS k g h]) (varS k f h), -- compatibility 1
      implies (conj [varS k f g, varW k g h]) (varS k f h)  -- compatibility 2
    ]
    | f <- fs, g <- fs, h <- fs
  ] ++ 
  [ implies (varS k f g) (varW k f g) | f <- fs, g <- fs ] ++ -- normality
  [ disj [ varS k f g, varS k g f ] | f <- fs, g <- fs, f /= g ] ++ -- totality (remove me to enjoy full power)
  [ conj [ varW k f f, neg (varS k f f) ] | f <- fs ] -- >= is reflexive & > is reflexive
  where
    fs = map fst sig

decode :: Int -> Model -> Signature -> Precedence
decode k m sig = (w, s)
  where
    fs = map fst sig
    w = Set.fromList [ (f, g) | f <- fs, g <- fs, evalFormula m (varW k f g) ]
    s = Set.fromList [ (f, g) | f <- fs, g <- fs, evalFormula m (varS k f g) ]
