module RewritePair where

import Term
import Rule
import INF
import SMT

data RewritePair

data Encoder = Encoder {
  _side_condition :: INFProblem -> Signature -> Formula, -- first TRS to be strictly oriented, second weakly
  _geq :: Rule -> Formula,
  _gt :: Rule -> Formula,
  _decode :: Model -> Signature -> RewritePair
}
