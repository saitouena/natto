module INF where

import Term
import CTRS

type Query = [(Term, Term)]

data INFProblem = SemiEquational (CTRS, Query) | Join (CTRS, Query) | Oriented (CTRS, Query)
-- the second argument of the tuple is CONDITION (existential closure of the conjunction of conditions)

-- TODO: avoid name collision
tupling :: Query -> (Term, Term)
tupling [q] = q
tupling qs = (F "__tp" (map fst qs), F "__tp" (map snd qs))
