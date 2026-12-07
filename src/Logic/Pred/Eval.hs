-- | Evaluation of predicate-logic formulas in a finite model.
--
-- Quantifiers range over their explicit domain or, if none is given, over
-- the model's domain. Arithmetic uses unbounded integers, so a term may
-- leave the domain (5 + 1 = 6); comparisons work on all integers and an
-- extensional predicate is false outside its listed tuples.
--
-- Cost: O(|D|^q · |φ|) for quantifier depth q (docs/algorithms.md);
-- correctness argument in docs/proofs/06-predicate-evaluation.md.
module Logic.Pred.Eval
  ( Env
  , evalTerm
  , evalFormula
  , Explanation (..)
  , explain
  ) where

import Data.List (find)
import Data.Maybe (fromMaybe)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Logic.Pred.Model
import Logic.Pred.Syntax
import Logic.Prop.Syntax (BinOp (..))

-- | Values of the variables in scope.
type Env = Map.Map Name Integer

evalTerm :: Env -> Term -> Integer
evalTerm env t = case t of
  TNum k -> k
  TVar x -> case Map.lookup x env of
    Just v -> v
    Nothing -> error ("evalTerm: unbound variable " ++ x ++ " (validate the model first)")
  TArith op a b ->
    let f = case op of
          Add -> (+)
          Sub -> (-)
          Mul -> (*)
     in f (evalTerm env a) (evalTerm env b)
  TNeg a -> negate (evalTerm env a)

-- | Evaluate a formula in a validated model.
evalFormula :: Model -> Env -> Formula -> Bool
evalFormula m = go
  where
    go env f = case f of
      FConst b -> b
      FCmp op a b -> cmp op (evalTerm env a) (evalTerm env b)
      FPred p ts -> applyPred m p (map (evalTerm env) ts)
      FNot a -> not (go env a)
      FBin op a b -> case op of
        OpAnd -> go env a && go env b
        OpOr -> go env a || go env b
        OpXor -> go env a /= go env b
        OpImplies -> not (go env a) || go env b
        OpIff -> go env a == go env b
      FQuant q x dom body ->
        let values = domainOf m dom
            holds v = go (Map.insert x v env) body
         in case q of
              Forall -> all holds values
              Exists -> any holds values

cmp :: CmpOp -> Integer -> Integer -> Bool
cmp op = case op of
  CEq -> (==)
  CNeq -> (/=)
  CLt -> (<)
  CGt -> (>)
  CLe -> (<=)
  CGe -> (>=)

domainOf :: Model -> Maybe Domain -> Domain
domainOf m dom = case dom of
  Just d -> d
  Nothing -> fromMaybe (error "domainOf: no domain (validate the model first)") (modelDomain m)

applyPred :: Model -> Name -> [Integer] -> Bool
applyPred m p args = case Map.lookup p (modelPredicates m) of
  Just (Extensional _ tuples) -> args `Set.member` tuples
  Just (Defined params body) -> evalFormula m (Map.fromList (zip params args)) body
  Nothing -> error ("applyPred: unknown predicate " ++ p ++ " (validate the model first)")

-- | The value of a closed formula with the bindings that explain it: for a
-- false ∀ the first counterexample, for a true ∃ the first witness, and so
-- on through the leading quantifiers.
data Explanation = Explanation
  { exValue :: Bool
  , exBindings :: [(Quantifier, Name, Integer)]
  }
  deriving stock (Eq, Show)

explain :: Model -> Formula -> Explanation
explain m f0 = Explanation v (go Map.empty f0 v)
  where
    v = evalFormula m Map.empty f0
    go env f expected = case f of
      FQuant q x dom body
        | (q == Forall && not expected) || (q == Exists && expected) ->
            case find (\val -> evalFormula m (Map.insert x val env) body == expected) (domainOf m dom) of
              Just val -> (q, x, val) : go (Map.insert x val env) body expected
              Nothing -> []
      _ -> []
