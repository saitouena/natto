module EncodingFinite where

import Data.List
import Term
import Rule
import TRS
import SMT
import Finite

-- all bit vectors of length n
bitVectors :: Int -> [[Int]]
bitVectors n = sequence (replicate n [0, 1])

-- a variable that represents the value of f_A(v_1,...,v_n)
var_f_A :: Int -> String -> [Int] -> Formula
var_f_A k f vs =
  FVar ("fA_" ++ show k ++ "_" ++ f ++ "_" ++ 
        intercalate "_" [ show v | v <- vs ])

var_alpha_t' :: Assignment -> Term -> String
var_alpha_t' alpha (V x)
  | Just n <- lookup x alpha = "a" ++ show n
  | otherwise = error "var_alpha_t'"
var_alpha_t' alpha (F f ts) =
    intercalate "_" (("f" ++ f) : [ var_alpha_t' alpha t | t <- ts ])

-- v_{alpha,t}
var_alpha_t :: Int -> Assignment -> Term -> Formula
var_alpha_t k alpha t =
  FVar ("v_" ++ show k ++ "_" ++ var_alpha_t' alpha t)

-- f_A(v_1,...,v_n)
f_A :: Int -> String -> [Formula] -> Formula
f_A k f bs =
  conj 
    [ implies (conj bs') (var_f_A k f ns)
    | ns <- bitVectors (length bs),
      let bs' = [ if n == 0 then neg b else b | (n, b) <- zip ns bs ] ]

-- v_alpha,t <-> [alpha]_A(t)
value :: Int -> Assignment -> Term -> Formula
value k alpha t@(V x)
  | Just n <- lookup x alpha =
      iff (var_alpha_t k alpha t) 
          (if n == 0 then bottom else top)
  | otherwise = error "value"
value k alpha t@(F f ts) =
  iff (var_alpha_t k alpha t)
      (f_A k f [ var_alpha_t k alpha ti | ti <- ts ])

geq_B :: Formula -> Formula -> Formula
geq_B b1 b2 = disj [b1, neg b2] 

gt_B :: Formula -> Formula -> Formula
gt_B b1 b2 = conj [b1, neg b2] 

eq_B :: Formula -> Formula -> Formula
eq_B b1 b2 = iff b1 b2

rel_A :: (Formula -> Formula -> Formula) -> Int -> Rule -> Formula
rel_A rel_B k (l, r) =
  conj 
    ([ value k alpha t 
     | alpha <- assignments 2 xs, 
       t <- union (subterms l) (subterms r) ] ++
     [ rel_B (var_alpha_t k alpha l) (var_alpha_t k alpha r)
     | alpha <- assignments 2 xs ])
  where
    xs = Rule.variables (l, r)

eq_A :: Int -> Rule -> Formula
eq_A k rule = rel_A eq_B k rule

geq_A :: Int -> Rule -> Formula
geq_A k rule = rel_A geq_B k rule

gt_A :: Int -> Rule -> Formula
gt_A k rule = rel_A gt_B k rule

well_defined :: Int -> (TRS, TRS) -> Signature -> Formula
well_defined _ _ _ = top

weakly_monotone :: Int -> (String, Int) -> Int -> Formula
weakly_monotone k (f, n) i =
  conj
    [ geq_B (var_f_A k f (vs1 ++ [1] ++ vs2))
            (var_f_A k f (vs1 ++ [0] ++ vs2))
    | vs1 <- bitVectors i,
      vs2 <- bitVectors (n - i - 1) ]

strictly_monotone :: Int -> (String, Int) -> Int -> Formula
strictly_monotone k (f, n) i = 
  conj
    [ gt_B (var_f_A k f (vs1 ++ [1] ++ vs2))
           (var_f_A k f (vs1 ++ [0] ++ vs2))
    | vs1 <- bitVectors i,
      vs2 <- bitVectors (n - i - 1) ]

weakly_simple :: Int -> (String, Int) -> Int -> Formula
weakly_simple k (f, n) i = 
  conj
    [ var_f_A k f (vs1 ++ [1] ++ vs2)
    | vs1 <- bitVectors i,
      vs2 <- bitVectors (n - i - 1) ]

-- existence of strictly simple position implies infinite domain
strictly_simple :: Int -> (String, Int) -> Int -> Formula
strictly_simple _ _ _ = bottom

invariant :: Int -> (String, Int) -> Int -> Formula
invariant k (f, n) i = 
  conj
    [ eq_B 
        (var_f_A k f (vs1 ++ [0] ++ vs2)) 
        (var_f_A k f (vs1 ++ [1] ++ vs2))
    | vs1 <- bitVectors i,
      vs2 <- bitVectors (n - i - 1) ]

decode_graph :: Int -> Model -> String -> Int -> [([Int], Int)]
decode_graph k model f n =
  [ (vs, if evalFormula model (var_f_A k f vs) then 1 else 0)
  | vs <- bitVectors n ] 

decode_interpretation :: Int -> Model -> String -> Int -> Finite.Interpretation
decode_interpretation k model f n = 
  (f, decode_graph k model f n)

decode_algebra :: Int -> Model -> Signature -> Finite.Algebra
decode_algebra k model sig = 
  (2, [ decode_interpretation k model f n | (f, n) <- sig ])
