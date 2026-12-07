-- | Truth tables.
module Logic.Prop.TruthTable
  ( TruthTable (..)
  , truthTable
  , renderTruthTable
  ) where

import qualified Data.Map.Strict as Map
import Logic.Prop.Eval
import Logic.Prop.Syntax

data TruthTable = TruthTable
  { ttVars :: [Var]
  , ttRows :: [([Bool], Bool)]
  -- ^ One row per assignment in binary counting order: the values of
  -- 'ttVars' and the value of the formula.
  }
  deriving stock (Eq, Show)

-- | The full truth table: 2^n rows for n variables. Θ(2^n · |φ|) time.
truthTable :: Prop -> TruthTable
truthTable p = TruthTable vs [ (map (env Map.!) vs, evalTotal env p) | env <- assignments vs ]
  where
    vs = variables p

-- | Render as an aligned text table with a header for the formula.
renderTruthTable :: Bool -> String -> TruthTable -> String
renderTruthTable ascii header (TruthTable vs rows) =
  unlines (map stripEnd (headerLine : ruleLine : map rowLine rows))
  where
    cols = vs ++ [header]
    widths = map (max 1 . length) cols
    cell w s = s ++ replicate (w - length s) ' '
    sep = if ascii then " | " else " │ "
    headerLine = joinCells (zipWith cell widths cols)
    ruleLine =
      if ascii
        then concatMapSep "-+-" (\w -> replicate w '-') widths
        else concatMapSep "─┼─" (\w -> replicate w '─') widths
    rowLine (vals, r) = joinCells (zipWith cell widths (map bit vals ++ [bit r]))
    bit b = if b then "1" else "0"
    joinCells = foldr1 (\a b -> a ++ sep ++ b)
    concatMapSep s f = foldr1 (\a b -> a ++ s ++ b) . map f
    stripEnd = reverse . dropWhile (== ' ') . reverse
