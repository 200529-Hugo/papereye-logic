-- | Integer-coded CNF, the input format of the SAT solvers (as in DIMACS:
-- variables are 1..n, a literal is ±v).
module Logic.SAT.CNF
  ( CNF (..)
  , Model
  , Encoding (..)
  , encodeClauses
  , decodeModel
  , satisfiesCNF
  , completeModel
  , Stats (..)
  , emptyStats
  , SolveResult (..)
  ) where

import qualified Data.IntMap.Strict as IntMap
import qualified Data.Map.Strict as Map
import Data.List (sort, nub)
import Logic.Prop.Eval (Assignment)
import Logic.Prop.NormalForm (Clause, Literal (..))
import Logic.Prop.Syntax (Var)

data CNF = CNF
  { cnfNumVars :: !Int
  , cnfClauses :: [[Int]]
  }
  deriving stock (Eq, Show)

-- | A (possibly partial) assignment to variable indices.
type Model = IntMap.IntMap Bool

-- | The mapping between variable names and indices.
data Encoding = Encoding
  { encIndex :: Map.Map Var Int
  , encName :: IntMap.IntMap Var
  }
  deriving stock (Eq, Show)

-- | Number the variables 1..n. The given variables come first, in order,
-- followed by any further variables of the clauses in sorted order. This
-- keeps the original variables at the lowest indices.
encodeClauses :: [Var] -> [Clause] -> (CNF, Encoding)
encodeClauses preferred cls = (CNF (length names) (map (map lit) cls), Encoding idx nm)
  where
    others = sort (nub [litVar l | c <- cls, l <- c, litVar l `notElem` preferred])
    names = nub preferred ++ others
    idx = Map.fromList (zip names [1 ..])
    nm = IntMap.fromList (zip [1 ..] names)
    lit (Literal v b) = let i = idx Map.! v in if b then i else negate i

-- | Translate a model back to named variables, keeping only the given names.
decodeModel :: Encoding -> [Var] -> Model -> Assignment
decodeModel enc keep m =
  Map.fromList
    [ (v, IntMap.findWithDefault False i m)
    | v <- keep
    , Just i <- [Map.lookup v (encIndex enc)]
    ]

-- | Does a (total) model satisfy every clause?
satisfiesCNF :: Model -> CNF -> Bool
satisfiesCNF m (CNF _ cls) = all (any holds) cls
  where
    holds l = IntMap.findWithDefault False (abs l) m == (l > 0)

-- | Extend a partial model to all n variables; unassigned variables become
-- false (they occur in no remaining clause, so any value works).
completeModel :: Int -> Model -> Model
completeModel n m = IntMap.union m (IntMap.fromList [(v, False) | v <- [1 .. n]])

-- | Search statistics, used by the benchmarks.
data Stats = Stats
  { stDecisions :: !Int
  -- ^ Branching literals chosen (DPLL).
  , stPropagations :: !Int
  -- ^ Literals assigned by unit propagation (DPLL).
  , stPureLiterals :: !Int
  -- ^ Literals assigned by the pure-literal rule (DPLL).
  , stConflicts :: !Int
  -- ^ Empty clauses reached (DPLL).
  , stAssignmentsChecked :: !Int
  -- ^ Complete assignments tested (brute force).
  }
  deriving stock (Eq, Show)

emptyStats :: Stats
emptyStats = Stats 0 0 0 0 0

data SolveResult = SolveResult
  { srModel :: Maybe Model
  , srStats :: !Stats
  }
  deriving stock (Eq, Show)
