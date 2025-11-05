module Algebra where

import Term
import Rule
import INF
import SMT

data Algebra

data Encoder =  Encoder {
  _side_condition :: INFProblem -> Signature -> Formula,
  _geq :: Rule -> Formula, -- ⩾_A
  _gt :: Rule -> Formula, -- >_A
  _weakly_simple :: (String, Int) -> Int -> Formula, -- weak simplicity of ⩾_A, for GWPO, 0-indexed
  _decode :: Model -> Signature -> Algebra
}
