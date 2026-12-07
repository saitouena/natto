module OrderConfig where

import Data.List.NonEmpty (NonEmpty)

import qualified Algebra as A
import qualified CorewriteQuintuple as CQ
import qualified CorewritePair as CP

parseConfig :: String -> Either String (NonEmpty CP.Class)
parseConfig = undefined
