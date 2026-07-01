module Main where

import Data.List.Split (splitOn)
import Options.Applicative
import Options.Applicative.Help.Pretty (Doc, pretty, vsep)

import ARIParser
import INF
import qualified CorewritePair as CRP
import qualified CorewriteQuintuple as CRQ
import qualified Algebra as A

data Command = Command
  { order :: String,
    file :: String }

opt :: Parser Command
opt = Command
  <$> strOption
    ( long "order"
    <> short 'o'
    <> metavar "ORDER"
    <> value "L-,L+,F,GTL+,GL-L-,GTF"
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
  [ pretty ("Order configuration grammar:" :: String)
  , pretty ("  C ::= O | O,C         comma-separated list of co-rewrite pairs" :: String)
  , pretty ("  O ::= L+              (⩾A, >A) with linear polynomial interpretation A over naturals" :: String)
  , pretty ("      | L-              (⩾A, >A) with linear polynomial interpretation A over negative integers" :: String)
  , pretty ("      | F               (=A, >A) with interpretation on {0,1}" :: String)
  , pretty ("      | F'              (=A ∩ ⩾A#, >A#) with interpretation A on {0,1}" :: String)
  , pretty ("      | GQ+             GWPO" :: String)
  , pretty ("  Q ::= L+              (⩾A, ⩾A#, >A#, ⩾A#, >A#) with linear polynomial interpretation over naturals" :: String)
  , pretty ("      | L-              (⩾A, ⩾A#, >A#, ⩾A#, >A#) with linear polynomial interpretation over negative integers" :: String)
  , pretty ("      | F               (=A, ⩾A#, >A#, ⩾A#, >A#) with interpretation A on {0,1}" :: String)
  , pretty ("      | T               trivial" :: String)
  , pretty ("      | P               precedence" :: String)
  , pretty ("Examples:" :: String)
  , pretty ("  natto TARGET" :: String)
  , pretty ("  natto -o 'L+' TARGET" :: String)
  , pretty ("  natto -o 'L-,GTF' TARGET" :: String)
  ]

corewritePair :: String -> CRP.Encoder
corewritePair "L+" = CRP.from_algebra_encoder (A.encoder 1 A.PNat)
corewritePair "L-" = CRP.from_algebra_encoder (A.encoder 1 A.PNeg)
corewritePair "F'" = CRP.via_model (A.encoder 1 A.Fin)
corewritePair "F" = CRP.from_algebra_encoder (A.encoder 1 A.Fin)
corewritePair ('G' : rest) =
  case crqs 1 rest of
    crq1 : crqs2 -> CRP.gwpo 0 crq1 crqs2
    _ -> error "corewritePair: G(WPO) takes more than 1 corewrite quintuples."
  where
    fromA i A.Fin
      | i > 1 = CRQ.model (A.encoder i A.Fin)
      | i == 1 =  CRQ.from_algebra (A.encoder i A.Fin)
      | otherwise = error "fromA: this case should not happen (bug)" 
    fromA i c
      | i > 1 = CRQ.from_algebra' (A.encoder i c)
      | i == 1 =  CRQ.from_algebra (A.encoder i c)
      | otherwise = error "fromA: this case should not happen (bug)" 
    crqs _ [] = []
    crqs i ('L' : '+' : r) = fromA i A.PNat : crqs (i+1) r
    crqs i ('L' : '-' : r) = fromA i A.PNeg : crqs (i+1) r
    crqs i ('F' : r) = fromA i A.Fin : crqs (i+1) r
    crqs i ('T' : r) = CRQ.trivial : crqs (i+1) r
    crqs i ('P' : r) = CRQ.prec i : crqs (i+1) r
    crqs _ r = error ("corewritePair: failed to parse remaining " ++ r)
corewritePair s = error ("corewritePair: " ++ s ++ " is not supported.")

corewritePairs :: String -> [CRP.Encoder]
corewritePairs s = [ corewritePair s' | s' <- splitOn "," s ]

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
