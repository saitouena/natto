module Main where

import Options.Applicative

import TRS
import ARIParser
import INF
import qualified EncodingPolynomial as EP
import Rule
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
    "poly-nat" -> inf (Main.polyN tool) f c
    "poly-int" -> inf (Main.polyZ tool) f c
    "poly-negint" -> inf (Main.polyNegInt tool) f c
    "wpo-poly-nat" -> undefined
    _ -> error ("order " ++ o ++ " is not supported")
  where tool = "z3"

-- TODO: sophisticate
inf :: (TRS -> TRS -> IO (Maybe Order)) -> String -> Bool -> IO ()
inf method filename _cert = do
  errorOrTRS <- readARI filename
  case errorOrTRS of
    Left e    -> error (show e)
    Right i -> do
      case i of
        Oriented (ctrs, qs) -> do
          result <- method [(Rule.flip (tupling qs))] (ctrs2trs ctrs) 
          case result of
            Nothing -> putStrLn "MAYBE"
            Just o -> report o
        _ -> error ("only oriented (C)TRSs are supported.")
  where
    report o = do
      putStrLn "YES"
      putStrLn ""
      putStr   (show o)

polyZ :: String -> TRS -> TRS -> IO (Maybe Order)
polyZ tool st nst = do
  m <- EP.polyZ tool st nst
  case m of
    Just a -> return (Just (PolyInt a))
    Nothing -> return Nothing

polyNegInt :: String -> TRS -> TRS -> IO (Maybe Order)
polyNegInt tool st nst = do
  m <- EP.polyNegInt tool st nst
  case m of
    Just a -> return (Just (PolyNegInt a))
    Nothing -> return Nothing

polyN :: String -> TRS -> TRS -> IO (Maybe Order)
polyN tool st nst = do
  m <- EP.polyN tool st nst
  case m of
    Just a -> return (Just (PolyNat a))
    Nothing -> return Nothing
