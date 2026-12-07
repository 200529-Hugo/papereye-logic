-- | Negation, conjunctive and disjunctive normal forms.
--
-- * 'toNNF' pushes negations to the variables and removes →, ↔ and ⊕.
-- * 'clausesOf' and 'cubesOf' distribute ∨ over ∧ (respectively ∧ over
--   ∨) on the NNF. The results are /equivalent/ to the input, but their
--   size can grow exponentially; see 'Logic.Prop.Tseitin' for a
--   linear-size, equisatisfiable alternative.
--
-- Correctness proofs: docs/proofs/02-normal-forms.md.
module Logic.Prop.NormalForm
  ( Literal (..)
  , Clause
  , Cube
  , negateLiteral
  , literalToProp
  , toNNF
  , clausesOf
  , cubesOf
  , clausesToProp
  , cubesToProp
  , toCNF
  , toDNF
  , isLiteral
  , isNNF
  , isCNF
  , isDNF
  ) where

import qualified Data.Set as Set
import Logic.Prop.Syntax

-- | A variable or its negation.
data Literal = Literal {litVar :: Var, litPositive :: Bool}
  deriving stock (Eq, Ord, Show)

-- | A disjunction of literals; the empty clause is ⊥.
type Clause = [Literal]

-- | A conjunction of literals; the empty cube is ⊤.
type Cube = [Literal]

negateLiteral :: Literal -> Literal
negateLiteral (Literal v b) = Literal v (not b)

literalToProp :: Literal -> Prop
literalToProp (Literal v True) = Var v
literalToProp (Literal v False) = Not (Var v)

-- | Negation normal form. Constants are kept (⊤ and ⊥ are allowed in NNF).
-- ↔ and ⊕ duplicate their operands, so nested biconditionals can grow
-- exponentially; every other connective is translated in linear size.
toNNF :: Prop -> Prop
toNNF = nnf True
  where
    -- @nnf pos p@ is an NNF of p when pos holds and of ¬p otherwise.
    nnf pos p = case p of
      Const b -> Const (b == pos)
      Var v -> if pos then Var v else Not (Var v)
      Not a -> nnf (not pos) a
      And a b
        | pos -> And (nnf True a) (nnf True b)
        | otherwise -> Or (nnf False a) (nnf False b)
      Or a b
        | pos -> Or (nnf True a) (nnf True b)
        | otherwise -> And (nnf False a) (nnf False b)
      Implies a b
        | pos -> Or (nnf False a) (nnf True b)
        | otherwise -> And (nnf True a) (nnf False b)
      Iff a b
        | pos -> equal a b
        | otherwise -> differ a b
      Xor a b
        | pos -> differ a b
        | otherwise -> equal a b
      where
        -- (¬a ∨ b) ∧ (a ∨ ¬b)
        equal a b = And (Or (nnf False a) (nnf True b)) (Or (nnf True a) (nnf False b))
        -- (a ∨ b) ∧ (¬a ∨ ¬b)
        differ a b = And (Or (nnf True a) (nnf True b)) (Or (nnf False a) (nnf False b))

-- | Clauses of an equivalent CNF. Clauses are kept as sets of literals and
-- normalised after every distribution step: tautological clauses (x ∨ ¬x)
-- are dropped and duplicates merged. If the empty clause arises the result
-- is the single empty clause (⊥). Clauses come out in a canonical sorted
-- order.
clausesOf :: Prop -> [Clause]
clausesOf = finish . go . toNNF
  where
    go p = case p of
      Const True -> Set.empty
      Const False -> Set.singleton Set.empty
      Var v -> Set.singleton (Set.singleton (Literal v True))
      Not (Var v) -> Set.singleton (Set.singleton (Literal v False))
      And a b -> go a `Set.union` go b
      Or a b -> product' (go a) (go b)
      _ -> error "clausesOf: input is not in NNF"

-- | Cubes of an equivalent DNF, normalised dually to 'clausesOf':
-- contradictory cubes (x ∧ ¬x) are dropped; an empty cube makes the result
-- ⊤.
cubesOf :: Prop -> [Cube]
cubesOf = finish . go . toNNF
  where
    go p = case p of
      Const True -> Set.singleton Set.empty
      Const False -> Set.empty
      Var v -> Set.singleton (Set.singleton (Literal v True))
      Not (Var v) -> Set.singleton (Set.singleton (Literal v False))
      Or a b -> go a `Set.union` go b
      And a b -> product' (go a) (go b)
      _ -> error "cubesOf: input is not in NNF"

-- | Pairwise unions, without the ones containing x and ¬x.
product' :: Set.Set (Set.Set Literal) -> Set.Set (Set.Set Literal) -> Set.Set (Set.Set Literal)
product' xs ys =
  Set.fromList
    [ u
    | x <- Set.toList xs
    , y <- Set.toList ys
    , let u = x `Set.union` y
    , not (complementary u)
    ]

complementary :: Set.Set Literal -> Bool
complementary s = any (\l -> negateLiteral l `Set.member` s) (Set.toList s)

finish :: Set.Set (Set.Set Literal) -> [[Literal]]
finish cs
  | Set.member Set.empty cs = [[]]
  | otherwise = map Set.toList (Set.toList cs)

clausesToProp :: [Clause] -> Prop
clausesToProp = conj . map (disj . map literalToProp)

cubesToProp :: [Cube] -> Prop
cubesToProp = disj . map (conj . map literalToProp)

toCNF :: Prop -> Prop
toCNF = clausesToProp . clausesOf

toDNF :: Prop -> Prop
toDNF = cubesToProp . cubesOf

isLiteral :: Prop -> Bool
isLiteral p = case p of
  Var _ -> True
  Not (Var _) -> True
  _ -> False

-- | Only ∧, ∨, constants and negated variables.
isNNF :: Prop -> Bool
isNNF p = case p of
  Const _ -> True
  Var _ -> True
  Not (Var _) -> True
  And a b -> isNNF a && isNNF b
  Or a b -> isNNF a && isNNF b
  _ -> False

conjuncts, disjuncts :: Prop -> [Prop]
conjuncts (And a b) = conjuncts a ++ conjuncts b
conjuncts p = [p]
disjuncts (Or a b) = disjuncts a ++ disjuncts b
disjuncts p = [p]

-- | A conjunction of clauses. ⊤ is the empty conjunction and ⊥ the empty
-- clause.
isCNF :: Prop -> Bool
isCNF (Const True) = True
isCNF p = all isClause (conjuncts p)
  where
    isClause (Const False) = True
    isClause c = all isLiteral (disjuncts c)

-- | A disjunction of cubes. ⊥ is the empty disjunction and ⊤ the empty
-- cube.
isDNF :: Prop -> Bool
isDNF (Const False) = True
isDNF p = all isCube (disjuncts p)
  where
    isCube (Const True) = True
    isCube c = all isLiteral (conjuncts c)
