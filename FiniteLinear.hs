module FiniteLinear where

import Data.List

-- f_0 + f_1 x_1 + ... + f_n x_n
type Coefficients = (Int, [Int])

-- f(x1,...,xn) = f_0 + f_1 x_1 + ... + f_n x_n (modulo p)
type Interpretation = (String,Coefficients)

type Algebra = (Int, [Interpretation]) -- (p, interpretations)

modulus :: Algebra -> Int
modulus (p, _) = p

showMonomial :: (Int, String) -> String
showMonomial (0, _) = "0"
showMonomial (1, x) = x
showMonomial (n, x) = show n ++ " " ++ x

-- print as polynomials
showCoefficients :: Coefficients -> String
showCoefficients (a0, as) = 
  case ms1 ++ ms2 of
    [] -> "0"
    ms -> intercalate " + " ms
  where
    ms1 = [ showMonomial (ai, "x" ++ show i) 
          | (i, ai) <- zip [1 :: Int ..] as, ai /= 0 ]
    ms2 = if a0 == 0 then [] else [show a0]

showInterpretation :: Int -> Interpretation -> String
showInterpretation p (f, (a0,[])) =
  f ++ "_A = " ++ show a0 ++ " (mod " ++ show p ++ ")"
showInterpretation p (f, q@(_,as)) =
  f ++ "_A(" ++ xs ++ ") = " ++ showCoefficients q ++ " (mod " ++ show p ++ ")"
  where
    xs = intercalate "," [ "x" ++ show i | i <- [1 .. length as] ]

showAlgebra :: Algebra -> String
showAlgebra (p, interpretations) =
  unlines 
    [ "  " ++ showInterpretation p interpretation 
    | interpretation <- interpretations ] ++ "\n"
