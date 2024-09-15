module WPO where

-- WPO with linear polynomial on N
-- strict precedence (not quasi-)

import Data.List
import Term
import Rule
import CTRS
import SMT
import Polynomial as P
import Precedence
import Status

type Parameter = (P.Algebra, Precedence, Status)

showParameter :: Parameter -> String
showParameter (a, p, st) =
  showAlgebra a ++
  showPrecedence p ++
  showStatus st

functions :: CTRS -> (Term, Term) -> [String]
functions ctrs q = union (Rule.functions q) (CTRS.functions ctrs)

geqPol :: Polynomial -> Polynomial -> Bool
geqPol v1 v2 = all p (union (P.variables v1) (P.variables v2))
  where
    p x = P.coefficient x v1 >= P.coefficient x v2
 
gtPol :: Polynomial -> Polynomial -> Bool
gtPol v1 v2 = all p (union (P.variables v1) (P.variables v2))
  where
    p "" = P.coefficient "" v1 >  P.coefficient "" v2
    p x  = P.coefficient x  v1 >= P.coefficient x  v2

-- >=_A
geqA :: Algebra -> Term -> Term -> Bool
geqA a l r = WPO.geqPol (interpret a l) (interpret a r)

-- >_A
gtA :: Algebra -> Term -> Term -> Bool
gtA a l r = WPO.gtPol (interpret a l) (interpret a r)

geqWPO :: Parameter -> Term -> Term -> Bool
geqWPO (_, _, _) (V x) (V y) = x == y
geqWPO (a, _, _) s@(V _) t@(F _ _) = gtA a s t
geqWPO param@(a, _, st) s@(F _ _) t@(V _) =
  gtA a s t || (geqA a s t && any (\s' -> geqWPO param s' t) (args st s))
geqWPO param@(a, p, st) s@(F _ _) t@(F _ _) = 
  gtA a s t ||
    (geqA a s t &&
      (any (\s' -> geqWPO param s' t) (args st s) ||
       (all (\t' -> gtWPO param s t') (args st t) &&
        (gtPrec p s t || (geqPrec p s t && geqWPOLex param (args st s) (args st t))))))

gtWPO :: Parameter -> Term -> Term -> Bool
gtWPO (a, _, _) s@(V _) t = gtA a s t
gtWPO param@(a, _, st) s@(F _ _) t@(V _) =
  gtA a s t || (geqA a s t && any (\s' -> geqWPO param s' t) (args st s))
gtWPO param@(a, p, st) s@(F _ _) t@(F _ _) = 
  gtA a s t ||
    (geqA a s t &&
      (any (\s' -> geqWPO param s' t) (args st s) ||
       (all (\t' -> gtWPO param s t') (args st t) &&
        (gtPrec p s t || (geqPrec p s t && gtWPOLex param (args st s) (args st t))))))

-- args are assumed to be already filtered
geqWPOLex :: Parameter -> [Term] -> [Term] -> Bool
geqWPOLex _ [] [] = True
geqWPOLex _ [] (_ : _) = False
geqWPOLex _ (_ : _) []  = True
geqWPOLex param (s : ss) (t : ts) =
  gtWPO param s t || 
  (geqWPO param s t && geqWPOLex param ss ts)

gtWPOLex :: Parameter -> [Term] -> [Term] -> Bool
gtWPOLex _ [] [] = False
gtWPOLex _ [] (_ : _) = False
gtWPOLex _ (_ : _) []  = True
gtWPOLex param (s : ss) (t : ts) =
  gtWPO param s t || 
  (geqWPO param s t && gtWPOLex param ss ts)

-- Encoding functions.

type Table = [(Term,Term)]

varF0 :: String -> Exp
varF0 f = Var ("a_0_" ++ f) 

varFi :: String -> Int -> Formula
varFi f i = FVar ("a_" ++ show i ++ "_" ++ f) 

varPrec :: String -> Exp
varPrec f = Var ("p_" ++ f)

varStatus :: String -> Int -> Formula
varStatus f i = FVar ("st_" ++ show i ++ "_" ++ f) 

varGeqWPO :: Table -> Rule -> Formula
varGeqWPO table rule
  | Just i <- elemIndex rule table = FVar ("geqWPO_" ++ show i)
  | otherwise                      = error "varGeqWPO"

varGtWPO :: Table -> Rule -> Formula
varGtWPO table rule
  | Just i <- elemIndex rule table = FVar ("gtWPO_" ++ show i)
  | otherwise                      = error "varGtWPO"

constantPart :: Term -> Exp
constantPart (V _)    = Val 0
constantPart (F f ts) =
  SMT.plus (varF0 f : [ times01 (varFi f i) (constantPart ti)
                      | (i,ti) <- zip [1..] ts ])

coefficient :: String -> Term -> Exp
coefficient x (V y)
  | x == y    = Val 1
  | otherwise = Val 0
coefficient x (F f ts) =
  SMT.plus [ times01 (varFi f i) (WPO.coefficient x ti) | (i, ti) <- zip [1..] ts ]

-- -- s >=_A t
encodeGeqA :: Rule -> Formula
encodeGeqA rule@(l, r) =
  conj (SMT.geq (constantPart l) (constantPart r) :
        [ SMT.geq (WPO.coefficient x l) (WPO.coefficient x r) 
        | x <- Rule.variables rule ])

-- -- s >_A t
encodeGtA :: Rule -> Formula
encodeGtA rule@(l, r) =
  conj (SMT.gt (constantPart l) (constantPart r) :
        [ SMT.geq (WPO.coefficient x l) (WPO.coefficient x r) 
        | x <- Rule.variables rule ])

-- -- f >= g
encodeGeqPrec :: Rule -> Formula
encodeGeqPrec (F f _, F g _) = SMT.geq (varPrec f) (varPrec g)
encodeGeqPrec _ = error "encodeGeqPrec"

-- -- f > g
encodeGtPrec :: Rule -> Formula
encodeGtPrec (F f _, F g _) = SMT.gt (varPrec f) (varPrec g)
encodeGtPrec _ = error "encodeGtPrec"

-- -- s >_wpo t
encodeGtWPO :: Table -> Rule -> Formula
encodeGtWPO _ rl@(V _, _) = encodeGtA rl
encodeGtWPO table rl@(F _ _, V _) =
  disj [ encodeGtA rl, conj [ encodeGeqA rl, encodeWPOSub table rl] ]
encodeGtWPO table rl@(F f ss, F g ts) =
  disj [ encodeGtA rl,
    conj [ encodeGeqA rl,
      disj [
        encodeWPOSub table rl,
        conj [
          encodeWPOArgs table rl,
          disj [
            encodeGtPrec rl,
            -- only strict precedence is considered for now
            if f == g then encodeGtWPOLex table f ss ts else bottom
          ]
        ]
      ]
    ]
  ]

encodeWPOSub :: Table -> Rule -> Formula
encodeWPOSub table (F f ss, t) =
 disj [ conj [ varStatus f i, varGeqWPO table (s', t) ] | (s', i) <- zip ss [1..] ]
encodeWPOSub _ _ = error "encodeWPOSub"

encodeWPOArgs :: Table -> Rule -> Formula
encodeWPOArgs table (s, F g ts) =
 disj [ implies (varStatus g j) (varGtWPO table (s, t')) | (t', j) <- zip ts [1..] ]
encodeWPOArgs _ _ = error "encodeWPOArgs"

encodeGtWPOLex :: Table -> String -> [Term] -> [Term] -> Formula
encodeGtWPOLex tbl f ss ts = encodeGtWPOLex' tbl f 1 ss ts

encodeGtWPOLex' :: Table -> String -> Int -> [Term] -> [Term] -> Formula
encodeGtWPOLex' _ _ _ [] [] = bottom
encodeGtWPOLex' tbl f i (s : ss) (t : ts) =
  disj [ conj [ varStatus f i, varGtWPO tbl (s, t) ],
         conj [ implies (varStatus f i) (varGeqWPO tbl (s, t)), encodeGtWPOLex' tbl f (i+1) ss ts ] ]
encodeGtWPOLex' _ _ _ _ _ = error "length of terms must be the same"

encodeGeqWPOLex :: Table -> String -> [Term] -> [Term] -> Formula
encodeGeqWPOLex tbl f ss ts = encodeGeqWPOLex' tbl f 1 ss ts

encodeGeqWPOLex' :: Table -> String -> Int -> [Term] -> [Term] -> Formula
encodeGeqWPOLex' _ _ _ [] [] = top
encodeGeqWPOLex' tbl f i (s : ss) (t : ts) =
  disj [ conj [ varStatus f i, varGtWPO tbl (s, t) ],
         conj [ implies (varStatus f i) (varGeqWPO tbl (s, t)), encodeGtWPOLex' tbl f (i+1) ss ts ] ]
encodeGeqWPOLex' _ _ _ _ _ = error "length of terms must be the same"

-- encodeGtSPO1 :: Table -> Rule -> Formula
-- encodeGtSPO1 table (F _ ss, t) =
--   disj [ if si == t then top else varGtSPO table (si, t) | si <- ss ]
-- encodeGtSPO1 _ _ = error "encodeGtSPO1"

-- encodeGtSPO23 :: Table -> Rule -> Formula
-- encodeGtSPO23 table (s@(F _ ss), t@(F _ ts)) =
--   conj [conj [ varGtSPO table (s, ti) | ti <- ts ],
--         disj [ encodeGtB (s, t), 
--               conj [encodeGeqB (s, t), encodeGtSPOLex table ss ts]]]
-- encodeGtSPO23 _ _ = error "encodeGtSPO2"

-- -- ss >_spo^lex ts
-- encodeGtSPOLex :: Table -> [Term] -> [Term] -> Formula
-- encodeGtSPOLex _ [] []       = bottom
-- encodeGtSPOLex _ [] (_ : _)  = bottom
-- encodeGtSPOLex _ (_ : _) []  = top
-- encodeGtSPOLex table (s : ss) (t : ts) =
--   disj [varGtSPO table (s, t),
--         if s == t then encodeGtSPOLex table ss ts else bottom ]

-- encodeWPO :: TRS -> Formula
-- encodeWPO trs =
--   conj ([ varGtSPO table rule | rule <- trs ] ++
--         [ conj [SMT.geq (varF0 f) (Val 0), 
--                 SMT.geq (varF0 (f ++ "#")) (Val 0)]
--         | f <- fs ] ++
--         [ encodeGeqA rule | rule <- trs ] ++
--         [ implies (varGtSPO  table rule) (encodeGtSPO  table rule) | rule <- table ])
--   where 
--     fs = TRS.functions trs
--     table = nub [ (s, t) | (l, r) <- trs, s <- subterms l, t <- subterms r ]

-- encodeWPO_nosharp :: TRS -> Formula
-- encodeWPO_nosharp trs =
--   conj (encodeWPO trs : 
--         [ SMT.eq (varF0 f) (varF0 (f ++ "#")) | (f, _) <- sig ] ++
--         [ conj [ iff (varFi f i) (varFi (f ++ "#") i)  | (f, n) <- sig, i <- [1..n] ]])
--   where
--     sig = TRS.signatureOf trs

-- encodeWPO_noprec :: TRS -> Formula
-- encodeWPO_noprec trs =
--   conj (encodeWPO trs : 
--         [ SMT.eq (varPrec f) (Val 0) | f <- TRS.functions trs ])

-- -- Encoding functions for WPO.

-- encodeLinearWPO :: TRS -> Formula
-- encodeLinearWPO trs =
--   conj (encodeWPO trs : 
--         [ SMT.eq (varF0 f) (varF0 (f ++ "#")) | (f, _) <- sig ] ++
--         [ conj [varFi f i, varFi (f ++ "#") i] | (f, n) <- sig, i <- [1..n] ])
--   where
--     sig = TRS.signatureOf trs

-- -- Encoding functions for KBO.

-- varW0 :: Exp
-- varW0 = Var "w0"

-- encodeValidityOfWeight :: Signature -> Formula
-- encodeValidityOfWeight sig =
--   conj (Gt varW0 (Val 0) :
--         [ Geq (varF0 f) varW0   | (f, 0) <- sig ] ++
--         [ Geq (varF0 f) (Val 0) | (f, n) <- sig, n > 0 ])

-- encodeAdmissibility1 :: Signature -> String -> Formula
-- encodeAdmissibility1 sig f =
--   disj [Gt (varF0 f) (Val 0),
--         conj [ Geq (varPrec f) (varPrec g) | (g, _) <- sig ] ]

-- encodeAdmissibility :: Signature -> Formula
-- encodeAdmissibility sig = 
--   conj [ encodeAdmissibility1 sig f | (f, 1) <- sig ] 

-- encodeKBO :: TRS -> Formula
-- encodeKBO trs =
--   conj [encodeLinearWPO trs,
--         encodeValidityOfWeight sig,
--         encodeAdmissibility sig ]
--   where
--     sig = TRS.signatureOf trs

-- -- Decoding functions

-- decodeInterpretation :: String -> Int -> Model -> Interpretation
-- decodeInterpretation f n model = (f, (f0, fs))
--   where 
--     f0 = evalExp model (varF0 f)
--     fs = [ if evalFormula model (varFi f i) then 1 else 0 | i <- [1 .. n] ]

-- decodeAlgebra :: TRS -> Model -> Algebra
-- decodeAlgebra trs model =
--   [ decodeInterpretation g n model 
--   | (f, n) <- TRS.signatureOf trs, g <- [f, f ++ "#"] ]

-- decodePrecedence :: TRS -> Model -> Precedence
-- decodePrecedence trs model =
--   [ (f, evalExp model (varPrec f)) | f <- TRS.functions trs ]

-- decode :: TRS -> Model -> Parameter
-- decode trs model =
--   (decodeAlgebra trs model,
--    decodePrecedence trs model)

-- checkGtGWPO :: Parameter -> TRS -> IO ()
-- checkGtGWPO _ [] = return ()
-- checkGtGWPO param (rule@(s, t) : trs)
--   | gtGWPO param s t = checkGtGWPO param trs
--   | otherwise       = 
--     error ("checkGtGWPO: " ++ showRule rule ++ " is not oriented.\n" ++ show (Linear param) ++ "\n")

-- solve :: (TRS -> Formula) -> String -> TRS -> IO (Maybe Order)
-- solve encode tool trs = do
--   result <- sat tool (encode trs)
--   case result of
--     Nothing    -> return Nothing
--     Just model -> do
--       let param = decode trs model
--       checkGtGWPO param trs
--       return (Just (Linear param))

