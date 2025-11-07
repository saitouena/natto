module Main where

import Options.Applicative

import ARIParser
import INF
import qualified CorewritePair as CRP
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
    <> help "term ordering (options: L+, L-, G{L+,L-,T,P}+)")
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

rewritePair :: String -> CRP.Encoder
rewritePair "L+" = CRP.from_algebra_encoder (A.encoder 1 A.PNat)
rewritePair "L-" = CRP.from_algebra_encoder (A.encoder 1 A.PNeg)
rewritePair ('G' : rest) =
  case rts 1 rest of
    rt1 : rts2 -> CRP.gwpo 0 rt1 rts2
    _ -> error "rewritePair: G(WPO) takes more than 1 rewrite triples."
  where
    fromA i c
      | i > 1 = RT.from_algebra' (A.encoder i c)
      | i == 1 =  RT.from_algebra (A.encoder i c)
      | otherwise = error "fromA: this case should not happen (bug)" 
    rts _ [] = []
    rts i ('L' : '+' : r) = fromA i A.PNat : rts (i+1) r
    rts i ('L' : '-' : r) = fromA i A.PNeg : rts (i+1) r
    rts i ('T' : r) = RT.trivial : rts (i+1) r
    rts i ('P' : r) = RT.prec i : rts (i+1) r
    rts _ r = error ("rewritePair: failed to parse remaining " ++ r)
rewritePair s = error ("rewritePair: " ++ s ++ " is not supported.") 

dispatch :: Command -> IO ()
dispatch (Command o f c) = inf (rewritePair o) f c

inf :: CRP.Encoder -> String -> Bool -> IO ()
inf method filename _c = do -- TODO: certification
  errorOrTRS <- readARI filename
  case errorOrTRS of
    Left e    -> error (show e)
    Right p@(Oriented (ctrs, qs)) -> do
      m <- CRP.solve (Oriented (ctrs, [q])) method
      case m of 
        Just rp -> do
          putStrLn "YES"
          putStrLn (show p)
          if length qs > 1
            then do
              putStrLn "tupling transformation results in the following equivalent reachability problem."
              putStrLn (show (Oriented (ctrs, [q]))) 
            else return ()
          putStrLn ("unsatisfiability by rewrite pair.")  
          putStrLn (show rp)
        Nothing -> putStrLn "MAYBE" >> putStrLn "no suitable rewrite pair is found."
      where
        q = tupling qs
    Right _ -> error "only oriented CTRS is supported."
