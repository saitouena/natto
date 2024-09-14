module EncodingPolynomial where

import Term
import Rule
import TRS
import SMT
import qualified PolynomialAlgebra as P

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

encodePolyZ :: [(Term, Term)] -> [(Term, Term)] -> Formula
encodePolyZ st nst =
  conj ([ encodeGtA rule | rule <- st] ++  
        [ encodeGeqA rule | rule <- nst])

encodePolyNegInt :: [(Term, Term)] -> [(Term, Term)] -> Formula
encodePolyNegInt st nst = conj (encodePolyZ st nst : [ SMT.geq (Val 0) (varF0 f) | f <- fs])
  where 
    fs = TRS.functions (st ++ nst)

encodePolyN :: [(Term, Term)] -> [(Term, Term)] -> Formula
encodePolyN st nst = conj (encodePolyZ st nst : [ SMT.geq (varF0 f) (Val 0) | f <- fs])
  where 
    fs = TRS.functions (st ++ nst)

-- Decoding functions

decodeInterpretation :: String -> Int -> Model -> P.Interpretation
decodeInterpretation f n model = (f, (f0, fs))
  where 
    f0 = evalExp model (varF0 f)
    fs = [ if evalFormula model (varFi f i) then 1 else 0 | i <- [1 .. n] ]

decode :: [(Term, Term)] -> [(Term, Term)] -> Model -> P.Algebra
decode st nst model =
  [ decodeInterpretation f n model 
  | (f, n) <- TRS.signatureOf (st ++ nst)]

checkGeqA :: P.Algebra -> TRS -> IO ()
checkGeqA _ [] = return ()
checkGeqA p (rule@(s, t) : trs)
  | P.geqA p s t = checkGeqA p trs
  | otherwise       = 
    error ("checkGeqA: " ++ showRule rule ++ " is not oriented.\n" ++ P.showAlgebra p ++ "\n")

checkGtA :: P.Algebra -> TRS -> IO ()
checkGtA _ [] = return ()
checkGtA p (rule@(s, t) : trs)
  | P.gtA p s t = checkGtA p trs
  | otherwise       = 
    error ("checkGtA: " ++ showRule rule ++ " is not oriented.\n" ++ P.showAlgebra p ++ "\n")

solve :: ([(Term, Term)] -> [(Term, Term)] -> Formula)
  -> String -> [(Term, Term)] -> [(Term, Term)] -> IO (Maybe P.Algebra)
solve encode tool st nst = do
  result <- sat tool (encode st nst)
  case result of
    Nothing    -> return Nothing
    Just model -> do
      let param = decode st nst model
      checkGtA param st
      checkGeqA param nst
      return (Just param)

polyZ :: String -> [(Term, Term)] -> [(Term, Term)] -> IO (Maybe P.Algebra)
polyZ tool st nst = solve encodePolyZ tool st nst

polyN :: String -> [(Term, Term)] -> [(Term, Term)] -> IO (Maybe P.Algebra)
polyN tool st nst = solve encodePolyN tool st nst

polyNegInt :: String -> [(Term, Term)] -> [(Term, Term)] -> IO (Maybe P.Algebra)
polyNegInt tool st nst = solve encodePolyNegInt tool st nst
