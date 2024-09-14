module Main where

import Options.Applicative

import Term
import CTRS
import ARIParser
import INF
import qualified PolyNat as PN
import qualified PolyInt as PI
import qualified PolyNegInt as PNI
import Order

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
    <> help "term ordering (options: poly-nat, poly-int, poly-negint, wpo-poly-nat)")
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
      ( fullDesc <> header "inf-tool - a tool for infeasibility" )

dispatch :: Command -> IO ()
dispatch (Command o f c) =
  case o of
    "poly-nat" -> inf (Main.polyNat tool) f c
    "poly-int" -> inf (Main.polyInt tool) f c
    "poly-negint" -> inf (Main.polyNegInt tool) f c
    "wpo-poly-nat" -> undefined
    _ -> error ("order " ++ o ++ " is not supported")
  where tool = "z3"

-- TODO: sophisticate
inf :: (CTRS -> (Term, Term) -> IO (Maybe Order)) -> String -> Bool -> IO ()
inf method filename _cert = do
  errorOrTRS <- readARI filename
  case errorOrTRS of
    Left e    -> error (show e)
    Right i -> do
      case i of
        Oriented (ctrs, qs) -> do
          result <- method ctrs (tupling qs)
          case result of
            Nothing -> putStrLn "MAYBE"
            Just o -> report o
        _ -> do
              putStrLn "MAYBE"
              putStrLn "only oriented (C)TRSs are supported."
  where
    report o = do
      putStrLn "YES"
      putStrLn ""
      putStr   (show o)

polyInt :: String -> CTRS -> (Term, Term) -> IO (Maybe Order)
polyInt tool ctrs q = do
  m <- PI.solve tool ctrs q
  case m of
    Just a -> return (Just (PolyInt a))
    Nothing -> return Nothing

polyNegInt :: String -> CTRS -> (Term, Term) -> IO (Maybe Order)
polyNegInt tool ctrs q = do
  m <- PNI.solve tool ctrs q
  case m of
    Just a -> return (Just (PolyNegInt a))
    Nothing -> return Nothing

polyNat :: String -> CTRS -> (Term, Term) -> IO (Maybe Order)
polyNat tool ctrs q = do
  m <- PN.solve tool ctrs q
  case m of
    Just a -> return (Just (PolyNat a))
    Nothing -> return Nothing
