module Finite where

import Data.List
import Term


type Interpretation = (String, [([Int], Int)])
type Algebra = (Int, [Interpretation])
-- The algebra A on {0,1} with f_A(0) = 1 and f_A(1) = 0 is 
-- represented by (2, [(("f",[0]),1), (("f",[1]),0)]).

type Assignment = [(String, Int)]

show_interpretation1 :: (String, ([Int], Int)) -> String
show_interpretation1 (f, ([], b)) =
  f ++ "_A = " ++ show b
show_interpretation1 (f, (as, b)) =
  f ++ "_A(" ++
  intercalate "," [ show a | a <- as ] ++
  ") = " ++
  show b

show_interpretation :: Interpretation -> String
show_interpretation (f, graph) =
  unlines [ show_interpretation1 (f, pair) | pair <- graph ]

show_interpretations :: [Interpretation] -> String
show_interpretations interpretations =
  concat 
    [ show_interpretation interpretation
    | interpretation <- interpretations ]

show_algebra :: Algebra -> String
show_algebra (k, interpretations) =
  "carrier: {" ++ intercalate "," [ show i | i <- [0 .. k-1] ] ++ "}\n" ++
  "interpretations:\n" ++
  "  " ++ (show_interpretations interpretations)

-- [alpha]_A(t)
interpret :: Algebra -> Assignment -> Term -> Int
interpret _ alpha (V x)
  | Just n <- lookup x alpha = n
interpret a@(_, interpretations) alpha (F f ts)
  | Just graph <- lookup f interpretations, 
    Just n <- lookup ms graph = n
  where ms = [ interpret a alpha t | t <- ts ] 
interpret _ _ _ = error "interpret"

assignments :: Int -> [String] -> [Assignment]
assignments k xs =
  [ zip xs vs | vs <- sequence [ [0 .. k-1] | _ <- [1 .. length xs] ] ]

-- s =_A t
eq_A :: Algebra -> Term -> Term -> Bool
eq_A a@(k, _) s t = 
  and [ interpret a alpha s == interpret a alpha t
      | alpha <- assignments k xs ]
  where xs = union (Term.variables s) (Term.variables t)

-- s >=_A t
geq_A :: Algebra -> Term -> Term -> Bool
geq_A a@(k, _) s t = 
  and [ interpret a alpha s >= interpret a alpha t
      | alpha <- assignments k xs ]
  where xs = union (Term.variables s) (Term.variables t)

gt_A :: Algebra -> Term -> Term -> Bool
gt_A a@(k, _) s t = 
  and [ interpret a alpha s > interpret a alpha t
      | alpha <- assignments k xs ]
  where xs = union (Term.variables s) (Term.variables t)


