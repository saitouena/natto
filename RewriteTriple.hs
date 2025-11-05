module RewriteTriple where

import Term
import Rule
import INF
import SMT

-- (⩾, ⊒, ⊐)
data RewriteTriple

data Encoder = Encoder {
  _side_condition :: INFProblem -> Signature -> Formula, -- first TRS to be strictly oriented, second weakly
  _geq' :: Rule -> Formula, -- ⩾
  _geq :: Rule -> Formula, -- ⊒
  _gt :: Rule -> Formula, -- ⊐
  _weakly_simple :: (String, Int) -> Int -> Formula, -- weak simplicity of ⊒, for GWPO, 0-indexed
  _decode :: Model -> Signature -> RewriteTriple
}
