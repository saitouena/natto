module OrderConfigParser (parseConfig) where

import Data.Bifunctor (first)
import Data.List.NonEmpty (NonEmpty(..))
import Text.Parsec
import Text.Parsec.String (Parser)

import qualified Algebra as A
import qualified CorewriteQuintuple as CQ
import qualified CorewritePair as CP

parseConfig :: String -> Either String (NonEmpty CP.Class)
parseConfig = first show . parse config "order configuration"

config :: Parser (NonEmpty CP.Class)
config = spaces *> ((:|) <$> pair <*> many (symbol "," *> pair)) <* eof

pair :: Parser CP.Class
pair =
      CP.ModelC <$> application "Model" algebra
  <|> application "GWPO" (CP.GWPOC <$> quintuple <*> many (symbol "," *> quintuple))
  <|> CP.AlgebraC <$> algebra

quintuple :: Parser CQ.Class
quintuple =
      CQ.ModelC <$> application "Model" algebra
  <|> CQ.MarkedC <$> application "Marked" algebra
  <|> CQ.TrivialC <$ symbol "Triv"
  <|> CQ.PrecedenceC <$ symbol "Prec"
  <|> CQ.AlgebraC <$> algebra

algebra :: Parser A.Class
algebra =
      A.PNat <$ symbol "Lin+"
  <|> A.PNeg <$ symbol "Lin-"
  <|> A.Fin <$ symbol "Bin"
  <|> A.FinLin <$> application "FinLin" modulus

application :: String -> Parser a -> Parser a
application name arguments =
  symbol name *> between (symbol "(") (symbol ")") arguments

symbol :: String -> Parser String
symbol name = try (string name) <* spaces

modulus :: Parser Int
modulus = do
  digits <- many1 (oneOf ['0' .. '9']) <?> "decimal modulus"
  let p = read digits :: Integer
  if p > toInteger (maxBound :: Int)
    then parserFail "FinLin modulus is outside the Int range"
    else if isPrime p
      then fromInteger p <$ spaces
      else parserFail "FinLin requires a prime modulus"

isPrime :: Integer -> Bool
isPrime p =
  p == 2 || (p > 2 && odd p && all (\d -> p `rem` d /= 0) divisors)
  where
    divisors = takeWhile (\d -> d * d <= p) [3, 5 ..]
