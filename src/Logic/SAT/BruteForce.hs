-- | Brute-force satisfiability: try every assignment.
--
-- Both variants enumerate assignments in binary counting order (variable 1,
-- or the alphabetically first variable, is the most significant bit; false
-- before true) and stop at the first model. Worst case Θ(2^n · |φ|).
module Logic.SAT.BruteForce
  ( bruteForceCNF
  , bruteForceProp
  , maxBruteForceVars
  ) where

import Data.Bits (testBit)
import qualified Data.IntMap.Strict as IntMap
import Logic.Prop.Eval
import Logic.Prop.Syntax
import Logic.SAT.CNF

-- | Above this many variables the enumeration space no longer fits in a
-- machine word.
maxBruteForceVars :: Int
maxBruteForceVars = 62

-- | Brute force on integer CNF. An assignment is an n-bit mask: bit (n - v)
-- holds the value of variable v.
bruteForceCNF :: CNF -> SolveResult
bruteForceCNF (CNF n cls)
  | n > maxBruteForceVars = error "bruteForceCNF: too many variables"
  | otherwise = go 0
  where
    total = 2 ^ n :: Int
    value mask v = testBit mask (n - v)
    holds mask l = value mask (abs l) == (l > 0)
    satisfied mask = all (any (holds mask)) cls
    go !mask
      | mask >= total = SolveResult Nothing (stats mask)
      | satisfied mask =
          SolveResult (Just (IntMap.fromList [(v, value mask v) | v <- [1 .. n]])) (stats (mask + 1))
      | otherwise = go (mask + 1)
    stats k = emptyStats {stAssignmentsChecked = k}

-- | Brute force directly on a formula (its truth table, row by row).
bruteForceProp :: Prop -> (Maybe Assignment, Stats)
bruteForceProp p = go 0 (assignments (variables p))
  where
    go !k [] = (Nothing, emptyStats {stAssignmentsChecked = k})
    go !k (env : rest)
      | evalTotal env p = (Just env, emptyStats {stAssignmentsChecked = k + 1})
      | otherwise = go (k + 1) rest
