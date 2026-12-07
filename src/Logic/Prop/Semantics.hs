-- | Semantic questions about formulas, answered by exhaustive enumeration.
--
-- These functions are the specification against which the transformations
-- and the SAT solvers are tested. All of them take Θ(2^n · |φ|) time in the
-- worst case for n variables; see docs/algorithms.md.
module Logic.Prop.Semantics
  ( models
  , firstModel
  , firstCountermodel
  , isSatisfiable
  , isTautology
  , isContradiction
  , countModels
  , Equivalence (..)
  , equivalence
  , equivalent
  ) where

import Data.List (find, sort, nub)
import Logic.Prop.Eval
import Logic.Prop.Syntax

-- | All satisfying assignments over the formula's own variables, in binary
-- counting order.
models :: Prop -> [Assignment]
models p = filter (`evalTotal` p) (assignments (variables p))

-- | The first model in binary counting order, if any.
firstModel :: Prop -> Maybe Assignment
firstModel p = find (`evalTotal` p) (assignments (variables p))

-- | The first falsifying assignment in binary counting order, if any.
firstCountermodel :: Prop -> Maybe Assignment
firstCountermodel p = find (not . (`evalTotal` p)) (assignments (variables p))

isSatisfiable :: Prop -> Bool
isSatisfiable = maybe False (const True) . firstModel

isTautology :: Prop -> Bool
isTautology = maybe True (const False) . firstCountermodel

isContradiction :: Prop -> Bool
isContradiction = not . isSatisfiable

countModels :: Prop -> Int
countModels = length . models

-- | Result of an equivalence check.
data Equivalence
  = Equivalent
  | Differ Assignment Bool Bool
  -- ^ A counterexample: an assignment and the values of both formulas.
  deriving stock (Eq, Show)

-- | Decide equivalence over the union of both variable sets; on failure
-- return the first distinguishing assignment.
equivalence :: Prop -> Prop -> Equivalence
equivalence p q =
  case find differs (assignments vs) of
    Nothing -> Equivalent
    Just env -> Differ env (evalTotal env p) (evalTotal env q)
  where
    vs = sort (nub (variables p ++ variables q))
    differs env = evalTotal env p /= evalTotal env q

equivalent :: Prop -> Prop -> Bool
equivalent p q = equivalence p q == Equivalent
