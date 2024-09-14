module EncodingPolyNat where

import Data.List

import Term
import Rule
import CRule
import TRS
import CTRS
import SMT
import qualified PolynomialAlgebra as P

functions :: CTRS -> (Term, Term) -> [String]
functions ctrs q = union (Rule.functions q) (CTRS.functions ctrs)

-- Encoding functions.

varF0 :: String -> Exp
varF0 f = Var ("a0_" ++ f) 

varFi :: String -> Int -> Formula
varFi f i = FVar ("a_" ++ show i ++ "_" ++ f) 

constantPart :: Term -> Exp
constantPart (V _)    = Val 0
constantPart (F f ts) =
  SMT.plus (varF0 f : [ times01 (varFi f i) (constantPart ti)
                      | (i,ti) <- zip [1..] ts ])

coefficient :: String -> Term -> Exp
coefficient x (V y)
  | x == y    = Val 1
  | otherwise = Val 0
coefficient x (F f ts) =
  SMT.plus [ times01 (varFi f i) (coefficient x ti) | (i, ti) <- zip [1..] ts ]

-- s >=_A t
encodeGeqA :: Rule -> Formula
encodeGeqA rule@(l, r) =
  conj (SMT.geq (constantPart l) (constantPart r) :
        [ SMT.geq (coefficient x l) (coefficient x r) 
        | x <- Rule.variables rule ])

-- s >_A t
encodeGtA :: Rule -> Formula
encodeGtA rule@(l, r) =
  conj (SMT.gt (constantPart l) (constantPart r) :
        [ SMT.geq (coefficient x l) (coefficient x r) 
        | x <- Rule.variables rule ])

cruleConstraint :: CRule -> Formula
cruleConstraint (cs, (l, r)) =
  disj (encodeGeqA (l, r) : [ encodeGtA (v, u) | (u, v) <- cs])

encodePolyN :: CTRS -> (Term, Term) -> Formula
encodePolyN ctrs q@(s, t) =
  conj (encodeGtA (t, s) :
        [ cruleConstraint crule | crule <- ctrs] ++
        [ SMT.geq (varF0 f) (Val 0) | f <- fs])
  where 
    fs = union (Rule.functions q) (CTRS.functions ctrs)

-- Decoding functions

decodeInterpretation :: String -> Int -> Model -> P.Interpretation
decodeInterpretation f n model = (f, (f0, fs))
  where 
    f0 = evalExp model (varF0 f)
    fs = [ if evalFormula model (varFi f i) then 1 else 0 | i <- [1 .. n] ]

decode :: CTRS -> Rule -> Model -> P.Algebra
decode ctrs q model =
  [ decodeInterpretation f n model 
  | (f, n) <- union (CTRS.signatureOf ctrs) (TRS.signatureOf [q])]

checkCRule :: P.Algebra -> CRule -> IO ()
checkCRule p rule@(cs, (l, r)) = 
  if P.geqA p l r || any (\(s, t) -> P.gtA p t s) cs
    then return ()
    else error ("checkCRule: " ++ showCRule rule ++ " is not oriented.\n" ++ P.showAlgebra p ++ "\n")

checkCTRS :: P.Algebra -> CTRS -> IO ()
checkCTRS a ctrs = mapM_ (checkCRule a) ctrs

checkQuery :: P.Algebra -> Rule -> IO ()
checkQuery p (s, t) = 
  if P.gtA p t s
    then return ()
    else error ("checkQuery: " ++ show s ++ " < " ++ show t ++ " is not oriented.\n" ++ P.showAlgebra p ++ "\n")

solve ::
  String -> CTRS -> (Term, Term) -> IO (Maybe P.Algebra)
solve tool ctrs q = do
  result <- sat tool (encodePolyN ctrs q)
  case result of
    Nothing    -> return Nothing
    Just model -> do
      let param = decode ctrs q model
      checkCTRS param ctrs
      checkQuery param q
      return (Just param)
