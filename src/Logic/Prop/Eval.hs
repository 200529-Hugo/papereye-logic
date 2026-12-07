-- | Evaluation of propositional formulas under an assignment.
module Logic.Prop.Eval
  ( Assignment
  , eval
  , evalTotal
  , assignments
  , assignmentFromList
  ) where

import qualified Data.Map.Strict as Map
import Logic.Prop.Syntax

-- | A (partial) assignment of truth values to variables.
type Assignment = Map.Map Var Bool

-- | Evaluate a formula. Fails with the list of unassigned variables if the
-- assignment does not cover every variable of the formula.
eval :: Assignment -> Prop -> Either [Var] Bool
eval env p = case filter (`Map.notMember` env) (variables p) of
  [] -> Right (evalTotal env p)
  missing -> Left missing

-- | Evaluate a formula; unassigned variables count as false. Callers that
-- need strictness use 'eval'. This is the semantic function ⟦·⟧ of the
-- proofs in docs/proofs.
evalTotal :: Assignment -> Prop -> Bool
evalTotal env = go
  where
    go p = case p of
      Const b -> b
      Var v -> Map.findWithDefault False v env
      Not a -> not (go a)
      And a b -> go a && go b
      Or a b -> go a || go b
      Xor a b -> go a /= go b
      Implies a b -> not (go a) || go b
      Iff a b -> go a == go b

-- | All 2^n assignments of the given variables, in binary counting order:
-- the first variable is the most significant bit and false comes before
-- true. For @[A, B]@: FF, FT, TF, TT.
assignments :: [Var] -> [Assignment]
assignments vs = map (Map.fromList . zip vs) (rows (length vs))
  where
    rows :: Int -> [[Bool]]
    rows 0 = [[]]
    rows k = [b : r | b <- [False, True], r <- rows (k - 1)]

assignmentFromList :: [(Var, Bool)] -> Assignment
assignmentFromList = Map.fromList
