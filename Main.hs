module Main where

import qualified Data.List.NonEmpty as NonEmpty
import Options.Applicative
import Options.Applicative.Help.Pretty (Doc, pretty, vsep)

import ARIParser
import INF
import qualified CorewritePair as CRP
import OrderConfigParser

data Command = Command
  { order :: String,
    file :: String }

opt :: Parser Command
opt = Command
  <$> strOption
    ( long "order"
    <> short 'o'
    <> metavar "ORDER"
    <> value "Lin-,Lin+,Bin,GWPO(Triv,Marked(Lin+)),GWPO(Lin-,Marked(Lin-)),GWPO(Triv,Model(Bin))"
    <> help "co-rewrite pair configuration")
  <*> argument str
    ( metavar "TARGET"
    <> help "target file in ARI format")

main :: IO ()
main = dispatch =<< execParser opts
  where
    opts = info (opt <**> helper)
      ( fullDesc
     <> header "Natto --- an infeasibility prover, 0.3 development version"
     <> footerDoc (Just nattoHelpFooter)
      )

nattoHelpFooter :: Doc
nattoHelpFooter = vsep
  [ pretty "Order configuration grammar:"
  , pretty "A configuration is a commma-separated list of co-rewrite pairs C (tried in this order)."
  , pretty "  C ::= A                   (⩾A, >A) induced from algebra A"
  , pretty "      | Model(A)            (=A ∩ ⩾A#, >A#) induced from algebra A"
  , pretty "      | GWPO(Q, ..., Q)     GWPO with one or more co-rewrite quintuples Q (first one is subject to simplicity)"
  , pretty "  A ::= Lin+                linear interpretation over naturals"
  , pretty "      | Lin-                linear interpretation over negative integers"
  , pretty "      | Bin                 interpretation on {0,1}"
  , pretty "      | FinLin(p)           finite linear interpretation modulo a prime p"
  , pretty "  Q ::= A                   co-rewrite quintuple (⩾A, ⩾A, >A, ⩾A, >A) induced from algebra A"
  , pretty "      | Model(A)            co-rewrite quintuple (=A, ⩾A#, >A#, ⩾A#, >A#) induced from algebra A"
  , pretty "      | Marked(A)           co-rewrite quintuple (⩾A, ⩾A#, >A#, ⩾A#, >A#) induced from algebra A"
  , pretty "      | Triv                trivial co-rewrite quintuple"
  , pretty "      | Prec                precedence-based co-rewrite quintuple"
  , pretty "Examples:"
  , pretty "  natto -o 'Lin+' target.ari"
  , pretty "  natto -o 'Lin-,GWPO(Lin-,Marked(Lin-)),GWPO(Triv,Model(Bin))' target.ari"
  ]

corewritePairs :: String -> [CRP.Encoder]
corewritePairs s =
  case parseConfig s of
    Left e -> error ("failed to parse configuration: " ++ show e)
    Right cs -> map (CRP.encoder) (NonEmpty.toList cs)

dispatch :: Command -> IO ()
dispatch (Command o f) = inf (corewritePairs o) f

inf :: [CRP.Encoder] -> String -> IO ()
inf method filename = do
  errorOrTRS <- readARI filename
  case errorOrTRS of
    Left e -> error (show e)
    Right (SemiEquational _) -> do
      putStrLn "MAYBE"
      putStrLn "semi-equalitional CTRS is not supported."
    Right (Join _) -> do
      putStrLn "MAYBE"
      putStrLn "join CTRS is not supported."
    Right p@(Oriented (ctrs, qs)) -> loop method
      where
        q = tupling qs
        loop [] = putStrLn "MAYBE" >> putStrLn "no suitable co-rewrite pair is found."
        loop (e : es) = do
          m <- CRP.solve (Oriented (ctrs, [q])) e
          case m of 
            Just rp -> proof rp
            Nothing -> loop es
        proof rp = do
          putStrLn "YES"
          putStrLn (show p)
          if length qs > 1
            then do
              putStrLn "tupling transformation results in the following equivalent reachability problem."
              putStrLn (show (Oriented (ctrs, [q]))) 
            else return ()
          putStrLn ("unsatisfiability by co-rewrite pair.")  
          putStrLn (show rp)
