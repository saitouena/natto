module Main where

import Options.Applicative

import ARIParser
import INF
import qualified RewritePair
import qualified Algebra

data Command = Command
  { order :: String,
    file :: String, 
    cert :: Bool }

opt :: Parser Command
opt = Command
  <$> strOption
    ( long "order"
    <> short 'o'
    <> metavar "ORDER"
    <> value "default"
    <> help "term ordering (options: P+)")
  <*> strOption
    ( long "file"
    <> short 'f'
    <> metavar "TARGET"
    <> help "target file in ARI format")
  <*> switch
    ( long "cert"
    <> short 'c'
    <> help "generate a certificate in CPF-3")

main :: IO ()
main = dispatch =<< execParser opts
  where
    opts = info (opt <**> helper)
      ( fullDesc <> header "natto - a tool for infeasibility" )

rewritePair :: String -> RewritePair.Encoder
rewritePair "P+" = RewritePair.from_algebra_encoder (Algebra.encoder 1 Algebra.PNat)
rewritePair "P-" = RewritePair.from_algebra_encoder (Algebra.encoder 1 Algebra.PNeg)
rewritePair s = error ("rewritePair: " ++ s ++ " is not supported.") 

dispatch :: Command -> IO ()
dispatch (Command o f c) = inf (rewritePair o) f c

inf :: RewritePair.Encoder -> String -> Bool -> IO ()
inf method filename _c = do -- TODO: certification
  errorOrTRS <- readARI filename
  case errorOrTRS of
    Left e    -> error (show e)
    Right p@(Oriented (ctrs, qs)) -> do
      m <- RewritePair.solve (Oriented (ctrs, [q])) method
      case m of 
        Just rp -> do
          putStrLn "YES"
          putStrLn (show p)
          putStrLn ("unsatisfiability by co-rewrite pair" ++ if length qs > 1 then " and tupling." else ".")  
          putStrLn (show rp)
        Nothing -> putStrLn "MAYBE" >> putStrLn "no suitable co-rewrite pair is found."
      where
        q = tupling qs
    Right _ -> error "only oriented CTRS is supported."
