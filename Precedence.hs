module Precedence where

import Data.List

import Term
import Rule
import SMT

type Precedence = [(String, Int)]

showPrecedence' :: Precedence -> String
showPrecedence' []  = error "showPrecedence"
showPrecedence' [(f,_)] = f
showPrecedence' ((f,m) : p@((_,n) : _))
  | m == n = f ++ " = " ++ showPrecedence' p
  | m >  n = f ++ " > " ++ showPrecedence' p
  | otherwise = error "showPrecedence"

showPrecedence :: Precedence -> String
showPrecedence []  =  
  "precedence:\n\n" ++ "    empty\n\n"
showPrecedence [_] = 
  "precedence:\n\n" ++ "    empty\n\n"
showPrecedence a = 
  "precedence:\n\n" ++
  "  " ++ showPrecedence' (sortBy f a) ++ "\n\n"
  where f (_,m) (_,n) = compare n m

-- encoding

varPrec :: Int -> String -> Exp
varPrec k f = Var ("p_" ++ show k ++ "_" ++ f)

geq :: Int -> Rule -> Formula
geq k (F f _, F g _) = SMT.geq (varPrec k f) (varPrec k g)
geq _ (s, t) = error ("geq: should not be called to " ++ show s ++ " and " ++ show t)

gt :: Int -> Rule -> Formula
gt k (F f _, F g _) = SMT.gt (varPrec k f) (varPrec k g)
gt _ (s, t) = error ("gt: should not be called to " ++ show s ++ " and " ++ show t)

decode :: Int -> Model -> Signature -> Precedence
decode k m sig = [ (f, evalExp m (varPrec k f)) | (f, _) <- sig ]
