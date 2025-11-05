module Main where

import Options.Applicative

import ARIParser
import INF
import qualified RewritePair as RP
import qualified RewriteTriple as RT
import qualified Algebra as A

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

rewritePair :: String -> RP.Encoder
rewritePair "P+" = RP.from_algebra_encoder (A.encoder 1 A.PNat)
rewritePair "P-" = RP.from_algebra_encoder (A.encoder 1 A.PNeg)
rewritePair ('G' : rest) =
  case algebras 1 rest of
    a1 : as -> RP.gwpo 0 (RT.from_algebra a1) (map RT.from_algebra' as)
    _ -> error "rewritePair: G(WPO) takes more than 1 rewrite triples."
  where
    algebras _ [] = []
    algebras i ('P' : '+' : r) = A.encoder i A.PNat : algebras (i+1) r
    algebras i ('P' : '-' : r) = A.encoder i A.PNeg : algebras (i+1) r
    algebras _ r = error ("rewritePair: failed to parse remaining " ++ r)
rewritePair s = error ("rewritePair: " ++ s ++ " is not supported.") 

dispatch :: Command -> IO ()
dispatch (Command o f c) = inf (rewritePair o) f c

inf :: RP.Encoder -> String -> Bool -> IO ()
inf method filename _c = do -- TODO: certification
  errorOrTRS <- readARI filename
  case errorOrTRS of
    Left e    -> error (show e)
    Right p@(Oriented (ctrs, qs)) -> do
      m <- RP.solve (Oriented (ctrs, [q])) method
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
