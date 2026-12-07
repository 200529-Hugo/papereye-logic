-- | Reading and writing the DIMACS CNF format.
--
-- > c a comment
-- > p cnf 3 2
-- > 1 -3 0
-- > 2 3 -1 0
--
-- Clauses end with 0 and may span lines. A line starting with @%@ ends the
-- clause section (used by the SATLIB benchmark files).
module Logic.SAT.Dimacs
  ( parseDimacs
  , renderDimacs
  ) where

import Data.Char (isDigit, isSpace)
import Logic.Lexer (Diagnostic (..), Pos (..))
import Logic.SAT.CNF

parseDimacs :: String -> Either Diagnostic CNF
parseDimacs src = do
  (hdrLine, nv, nc, rest) <- header numbered
  lits <- concat <$> mapM (lineLits nv) (takeWhile (not . isEnd . snd) rest)
  let (cls, trailing) = splitClauses lits
      cls' = if null trailing then cls else cls ++ [trailing]
  if length cls' /= nc
    then
      Left
        ( Diagnostic
            (Pos hdrLine 1)
            ( "header declares " ++ show nc ++ " clauses but the file contains "
                ++ show (length cls')
            )
        )
    else Right (CNF nv cls')
  where
    numbered =
      [ (i, l)
      | (i, l) <- zip [1 ..] (lines src)
      , not (isComment l)
      , not (all isSpace l)
      ]
    isComment l = take 1 (dropWhile isSpace l) == "c"
    isEnd l = take 1 (dropWhile isSpace l) == "%"

    header ((i, l) : rest) = case words l of
      ["p", "cnf", a, b]
        | isNum a && isNum b ->
            if read a > limit || read b > limit
              then Left (Diagnostic (Pos i 1) "number out of range in the header")
              else Right (i, fromInteger (read a), fromInteger (read b), rest)
      _ -> Left (Diagnostic (Pos i 1) "expected header 'p cnf <variables> <clauses>'")
    header [] = Left (Diagnostic (Pos 1 1) "missing header 'p cnf <variables> <clauses>'")

    lineLits nv (i, l) = mapM (lit nv i) (words l)
    lit nv i w = case w of
      ('-' : ds) | isNum ds -> check nv i (negate (read ds :: Integer))
      ds | isNum ds -> check nv i (read ds :: Integer)
      _ -> Left (Diagnostic (Pos i 1) ("not an integer literal: " ++ w))
    isNum ds = not (null ds) && all isDigit ds
    check :: Int -> Int -> Integer -> Either Diagnostic Int
    check nv i x
      | abs x > fromIntegral nv =
          Left (Diagnostic (Pos i 1) ("literal " ++ show x ++ " exceeds the declared " ++ show nv ++ " variables"))
      | otherwise = Right (fromInteger x)
    -- header values must fit comfortably in an Int
    limit = 2 ^ (62 :: Int) :: Integer

    splitClauses = go [] []
      where
        go acc cur [] = (reverse acc, reverse cur)
        go acc cur (0 : xs) = go (reverse cur : acc) [] xs
        go acc cur (x : xs) = go acc (x : cur) xs

renderDimacs :: [String] -> CNF -> String
renderDimacs comments (CNF n cls) =
  unlines $
    map ("c " ++) comments
      ++ ["p cnf " ++ show n ++ " " ++ show (length cls)]
      ++ [unwords (map show (c ++ [0])) | c <- cls]
