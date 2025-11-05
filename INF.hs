module INF where

import Data.List

import Term
import TRS
import CTRS

type Query = [(Term, Term)]

data INFProblem = SemiEquational (CTRS, Query) | Join (CTRS, Query) | Oriented (CTRS, Query)

showINF :: CTRS -> Query -> String -> String
showINF ctrs qs typ =
  "reachability problem:\n" ++ 
  "queries: "  ++ intercalate " /\\ " [ show s ++ " ->> " ++ show t | (s, t) <- qs ] ++ "\n" ++
  "CTRS (" ++ typ ++ "):\n" ++
  showCTRS ctrs

instance Show INFProblem where
  show (Oriented (ctrs, qs)) = showINF ctrs qs "oriented"
  show (SemiEquational (ctrs, qs)) = showINF ctrs qs "semi-equational"
  show (Join (ctrs, qs)) = showINF ctrs qs "join"

-- TODO: avoid name collision
tupling :: Query -> (Term, Term)
tupling [q] = q
tupling qs = (F "__tp" (map fst qs), F "__tp" (map snd qs))

signatureOf' :: (CTRS, Query) -> [(String, Int)] 
signatureOf' (ctrs, qs) = union (CTRS.signatureOf ctrs) (TRS.signatureOf qs)

signatureOf :: INFProblem -> [(String, Int)] 
signatureOf (SemiEquational (ctrs, qs)) = signatureOf' (ctrs, qs)
signatureOf (Join (ctrs, qs)) = signatureOf' (ctrs, qs)
signatureOf (Oriented (ctrs, qs)) = signatureOf' (ctrs, qs)
