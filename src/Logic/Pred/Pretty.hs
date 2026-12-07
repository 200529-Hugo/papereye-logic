-- | Pretty printing of predicate-logic formulas. Shares the connective
-- table of "Logic.Prop.Pretty" and adds quantifiers, comparisons and terms.
module Logic.Pred.Pretty
  ( prettyFormula
  , prettyTerm
  , prettyDomain
  , formulaTree
  , quantHeader
  ) where

import Data.List (intercalate)
import Logic.Pred.Syntax
import Logic.Prop.Pretty
import Logic.Prop.Syntax (BinOp)

-- | Render a formula. A quantifier whose body would otherwise swallow
-- following text is parenthesised, so printing and parsing round-trip.
prettyFormula :: Notation -> Formula -> String
prettyFormula n = go Nothing 0 True
  where
    -- ctx: minimum precedence that may appear unparenthesised here.
    -- open: True when nothing follows this subformula in the output.
    go :: Maybe BinOp -> Int -> Bool -> Formula -> String
    go parent ctx open f = case f of
      FConst b -> constSymbol n b
      FPred p ts -> p ++ "(" ++ intercalate ", " (map (prettyTerm n) ts) ++ ")"
      FCmp op a b -> prettyTerm n a ++ " " ++ cmpSymbol n op ++ " " ++ prettyTerm n b
      FNot a@(FCmp {}) -> notSymbol n ++ "(" ++ go Nothing 0 True a ++ ")"
      FNot a -> notSymbol n ++ go Nothing 6 open a
      FBin op a b ->
        let (q, assoc) = opInfo op
            lctx = if assoc == AssocLeft then q else q + 1
            rctx = if assoc == AssocRight then q else q + 1
            needParens = q < ctx || mixesJunctions parent op
            open' = open || needParens
            s = go (Just op) lctx False a ++ " " ++ opSymbol n op ++ " " ++ go (Just op) rctx open' b
         in if needParens then "(" ++ s ++ ")" else s
      FQuant qu x dom body ->
        let s = quantHeader n qu x dom ++ ". " ++ go Nothing 0 True body
         in if open then s else "(" ++ s ++ ")"

-- | @∀x ∈ {1..5}@ or @forall x in {1..5}@.
quantHeader :: Notation -> Quantifier -> Name -> Maybe Domain -> String
quantHeader n qu x dom = symbol qu ++ x ++ binder dom
  where
    symbol Forall = if n == Unicode then "∀" else "forall "
    symbol Exists = if n == Unicode then "∃" else "exists "
    binder Nothing = ""
    binder (Just d) = (if n == Unicode then " ∈ " else " in ") ++ prettyDomain d

cmpSymbol :: Notation -> CmpOp -> String
cmpSymbol n op = case op of
  CEq -> "="
  CNeq -> u "≠" "!="
  CLt -> "<"
  CGt -> ">"
  CLe -> u "≤" "<="
  CGe -> u "≥" ">="
  where
    u a b = if n == Unicode then a else b

-- | Terms: + and − bind weaker than *, unary minus binds tightest.
prettyTerm :: Notation -> Term -> String
prettyTerm _ = go 0
  where
    go :: Int -> Term -> String
    go ctx t = case t of
      TNum k -> show k
      TVar x -> x
      TNeg a -> "-" ++ go 3 a
      TArith op a b ->
        let q = if op == Mul then 2 else 1
            sym = case op of
              Add -> " + "
              Sub -> " - "
              Mul -> " * "
            s = go q a ++ sym ++ go (q + 1) b
         in if q < ctx then "(" ++ s ++ ")" else s

-- | Contiguous domains of three or more elements print as ranges.
prettyDomain :: Domain -> String
prettyDomain d = case d of
  (lo : _ : _ : _)
    | and (zipWith (\a b -> b == a + 1) d (drop 1 d)) ->
        "{" ++ show lo ++ ".." ++ show (last d) ++ "}"
  _ -> "{" ++ intercalate ", " (map show d) ++ "}"

formulaTree :: Notation -> Formula -> Tree
formulaTree n f = case f of
  FConst b -> Node (constSymbol n b) []
  FPred p ts -> Node (p ++ "(" ++ intercalate ", " (map (prettyTerm n) ts) ++ ")") []
  FCmp {} -> Node (prettyFormula n f) []
  FNot a -> Node (notSymbol n) [formulaTree n a]
  FBin op a b -> Node (opSymbol n op) [formulaTree n a, formulaTree n b]
  FQuant q x dom body -> Node (quantHeader n q x dom) [formulaTree n body]
