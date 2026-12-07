-- | Abstract syntax of first-order (predicate) logic over finite domains of
-- integers.
module Logic.Pred.Syntax
  ( Name
  , Term (..)
  , ArithOp (..)
  , CmpOp (..)
  , Quantifier (..)
  , Domain
  , mkDomain
  , Formula (..)
  , freeVars
  , termVars
  , predicateUses
  , quantifierDepth
  ) where

import qualified Data.Set as Set
import Logic.Prop.Syntax (BinOp (..))

type Name = String

-- | Integer terms. Literals are non-negative; a negative number is written
-- with unary minus.
data Term
  = TNum Integer
  | TVar Name
  | TArith ArithOp Term Term
  | TNeg Term
  deriving stock (Eq, Ord, Show)

data ArithOp = Add | Sub | Mul
  deriving stock (Eq, Ord, Show, Enum, Bounded)

data CmpOp = CEq | CNeq | CLt | CGt | CLe | CGe
  deriving stock (Eq, Ord, Show, Enum, Bounded)

data Quantifier = Forall | Exists
  deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | A finite domain: sorted, without duplicates.
type Domain = [Integer]

mkDomain :: [Integer] -> Domain
mkDomain = Set.toList . Set.fromList

data Formula
  = FConst Bool
  | FPred Name [Term]
  | FCmp CmpOp Term Term
  | FNot Formula
  | FBin BinOp Formula Formula
  | FQuant Quantifier Name (Maybe Domain) Formula
  -- ^ A quantifier with an optional explicit domain. Without one, the
  -- model's global domain is used.
  deriving stock (Eq, Ord, Show)

termVars :: Term -> Set.Set Name
termVars t = case t of
  TNum _ -> Set.empty
  TVar x -> Set.singleton x
  TArith _ a b -> termVars a `Set.union` termVars b
  TNeg a -> termVars a

-- | Variables not bound by a quantifier.
freeVars :: Formula -> Set.Set Name
freeVars f = case f of
  FConst _ -> Set.empty
  FPred _ ts -> Set.unions (map termVars ts)
  FCmp _ a b -> termVars a `Set.union` termVars b
  FNot a -> freeVars a
  FBin _ a b -> freeVars a `Set.union` freeVars b
  FQuant _ x _ body -> Set.delete x (freeVars body)

-- | Every predicate application: name and number of arguments.
predicateUses :: Formula -> [(Name, Int)]
predicateUses f = case f of
  FPred p ts -> [(p, length ts)]
  FNot a -> predicateUses a
  FBin _ a b -> predicateUses a ++ predicateUses b
  FQuant _ _ _ body -> predicateUses body
  _ -> []

-- | Maximum nesting of quantifiers; evaluation costs O(|D|^depth · |φ|).
quantifierDepth :: Formula -> Int
quantifierDepth f = case f of
  FNot a -> quantifierDepth a
  FBin _ a b -> max (quantifierDepth a) (quantifierDepth b)
  FQuant _ _ _ body -> 1 + quantifierDepth body
  _ -> 0
