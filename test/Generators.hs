-- | QuickCheck generators and shrinkers for formulas, CNFs and closed
-- predicate-logic formulas.
module Generators
  ( genVar
  , genProp
  , shrinkProp
  , forAllProp
  , genCNF
  , genClauses
  , genFormula
  , genClosedFormula
  , genDomain
  , substitute
  ) where

import qualified Data.Set as Set
import Logic.Pred.Syntax
import Logic.Prop.Syntax
import Logic.SAT.CNF
import Test.QuickCheck

-- | A small pool of names, so that formulas share variables often.
genVar :: Gen Var
genVar = elements ["A", "B", "C", "D", "E", "p", "q", "x1", "x'", "_v", "τ1"]

genProp :: Gen Prop
genProp = sized go
  where
    go 0 = leaf
    go k =
      frequency
        [ (2, leaf)
        , (2, Not <$> go (k - 1))
        , (6, binOp <*> go (k `div` 2) <*> go (k `div` 2))
        ]
    leaf = frequency [(1, Const <$> arbitrary), (6, Var <$> genVar)]
    binOp = elements [And, Or, Xor, Implies, Iff]

shrinkProp :: Prop -> [Prop]
shrinkProp p = case p of
  Const _ -> []
  Var _ -> [Const True, Const False]
  Not a -> a : (Not <$> shrinkProp a)
  _
    | Just (op, a, b) <- viewBinary p ->
        [a, b]
          ++ [binary op a' b | a' <- shrinkProp a]
          ++ [binary op a b' | b' <- shrinkProp b]
  _ -> []

-- | Property over generated formulas, sized so that 2^n stays small.
forAllProp :: Testable t => (Prop -> t) -> Property
forAllProp = forAllShrink (resize 12 genProp) shrinkProp

-- | Clauses over variables 1..n.
genClauses :: Int -> Gen [[Int]]
genClauses n = do
  m <- chooseInt (0, 4 * n)
  vectorOf m clause
  where
    clause = do
      k <- chooseInt (0, 4)
      vectorOf k (do v <- chooseInt (1, n); s <- arbitrary; pure (if s then v else negate v))

genCNF :: Gen CNF
genCNF = do
  n <- chooseInt (1, 10)
  CNF n <$> genClauses n

genDomain :: Gen Domain
genDomain = do
  k <- chooseInt (0, 4)
  mkDomain <$> vectorOf k (fromIntegral <$> chooseInt (-3, 5))

genTerm :: [Name] -> Int -> Gen Term
genTerm scope k
  | k <= 0 = leaf
  | otherwise =
      frequency
        [ (3, leaf)
        , (2, TArith <$> elements [Add, Sub, Mul] <*> genTerm scope (k `div` 2) <*> genTerm scope (k `div` 2))
        , (1, TNeg <$> genTerm scope (k - 1))
        ]
  where
    leaf
      | null scope = TNum . fromIntegral <$> chooseInt (0, 6)
      | otherwise = oneof [TNum . fromIntegral <$> chooseInt (0, 6), TVar <$> elements scope]

-- | Formulas whose free variables are drawn from the scope. Quantifiers
-- always carry an explicit domain and predicates are the fixed P/1, R/2.
genFormula :: [Name] -> Gen Formula
genFormula scope0 = sized (go scope0)
  where
    go scope k
      | k <= 0 = atom scope
      | otherwise =
          frequency
            [ (3, atom scope)
            , (2, FNot <$> go scope (k - 1))
            , (4, FBin <$> elements [OpAnd, OpOr, OpXor, OpImplies, OpIff] <*> go scope (k `div` 2) <*> go scope (k `div` 2))
            , (3, quant scope k)
            ]
    quant scope k = do
      q <- elements [Forall, Exists]
      x <- elements ["x", "y", "z"]
      d <- genDomain
      FQuant q x (Just d) <$> go (Set.toList (Set.insert x (Set.fromList scope))) (k - 1)
    atom scope =
      frequency
        [ (1, FConst <$> arbitrary)
        , (3, FCmp <$> elements [minBound .. maxBound] <*> genTerm scope 2 <*> genTerm scope 2)
        , (2, FPred "P" . pure <$> genTerm scope 1)
        , (1, FPred "R" <$> vectorOf 2 (genTerm scope 1))
        ]

genClosedFormula :: Gen Formula
genClosedFormula = resize 8 (genFormula [])

-- | Replace the free occurrences of a variable by a number.
substitute :: Name -> Integer -> Formula -> Formula
substitute x v f = case f of
  FConst _ -> f
  FPred p ts -> FPred p (map st ts)
  FCmp op a b -> FCmp op (st a) (st b)
  FNot a -> FNot (substitute x v a)
  FBin op a b -> FBin op (substitute x v a) (substitute x v b)
  FQuant q y d body
    | y == x -> f
    | otherwise -> FQuant q y d (substitute x v body)
  where
    st t = case t of
      TVar y | y == x -> TNum v
      TArith op a b -> TArith op (st a) (st b)
      TNeg a -> TNeg (st a)
      _ -> t
