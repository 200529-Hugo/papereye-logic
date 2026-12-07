-- | Abstract syntax of propositional logic.
module Logic.Prop.Syntax
  ( Var
  , Prop (..)
  , BinOp (..)
  , binary
  , viewBinary
  , variables
  , size
  , depth
  , conj
  , disj
  ) where

import Data.List (sort)
import qualified Data.Set as Set

-- | Propositional variables are identified by name.
type Var = String

-- | A propositional formula.
data Prop
  = Const Bool
  | Var Var
  | Not Prop
  | And Prop Prop
  | Or Prop Prop
  | Xor Prop Prop
  | Implies Prop Prop
  | Iff Prop Prop
  deriving stock (Eq, Ord, Show)

-- | The binary connectives, used to treat them uniformly where possible.
data BinOp = OpAnd | OpOr | OpXor | OpImplies | OpIff
  deriving stock (Eq, Ord, Show, Enum, Bounded)

binary :: BinOp -> Prop -> Prop -> Prop
binary op = case op of
  OpAnd -> And
  OpOr -> Or
  OpXor -> Xor
  OpImplies -> Implies
  OpIff -> Iff

viewBinary :: Prop -> Maybe (BinOp, Prop, Prop)
viewBinary p = case p of
  And a b -> Just (OpAnd, a, b)
  Or a b -> Just (OpOr, a, b)
  Xor a b -> Just (OpXor, a, b)
  Implies a b -> Just (OpImplies, a, b)
  Iff a b -> Just (OpIff, a, b)
  _ -> Nothing

-- | The variables of a formula, sorted and without duplicates.
variables :: Prop -> [Var]
variables = sort . Set.toList . go Set.empty
  where
    go acc p = case p of
      Const _ -> acc
      Var v -> Set.insert v acc
      Not a -> go acc a
      _ | Just (_, a, b) <- viewBinary p -> go (go acc a) b
      _ -> acc

-- | Number of nodes in the syntax tree.
size :: Prop -> Int
size p = case p of
  Const _ -> 1
  Var _ -> 1
  Not a -> 1 + size a
  _ | Just (_, a, b) <- viewBinary p -> 1 + size a + size b
  _ -> 1

-- | Height of the syntax tree (a leaf has depth 1).
depth :: Prop -> Int
depth p = case p of
  Const _ -> 1
  Var _ -> 1
  Not a -> 1 + depth a
  _ | Just (_, a, b) <- viewBinary p -> 1 + max (depth a) (depth b)
  _ -> 1

-- | Conjunction of a list; the empty conjunction is ⊤.
conj :: [Prop] -> Prop
conj [] = Const True
conj ps = foldl1 And ps

-- | Disjunction of a list; the empty disjunction is ⊥.
disj :: [Prop] -> Prop
disj [] = Const False
disj ps = foldl1 Or ps
