-- | Pretty printing of propositional formulas with minimal parentheses.
--
-- The printer and "Logic.Prop.Parser" share one precedence and
-- associativity table, which guarantees the round-trip property
-- @parseProp (pretty n p) == Right p@ for every formula @p@ (tested with
-- QuickCheck and argued in docs/proofs/01-parsing.md). Extra parentheses
-- never change the parse, so the readability exception below keeps it.
module Logic.Prop.Pretty
  ( Notation (..)
  , Assoc (..)
  , opInfo
  , opSymbol
  , notSymbol
  , constSymbol
  , mixesJunctions
  , pretty
  , prettyU
  , Tree (..)
  , renderTree
  , propTree
  ) where

import Logic.Prop.Syntax

-- | Output notation.
data Notation = Unicode | Ascii
  deriving stock (Eq, Show)

data Assoc = AssocLeft | AssocRight
  deriving stock (Eq, Show)

-- | Binding strength (higher binds tighter) and associativity.
opInfo :: BinOp -> (Int, Assoc)
opInfo op = case op of
  OpIff -> (1, AssocRight)
  OpImplies -> (2, AssocRight)
  OpOr -> (3, AssocLeft)
  OpXor -> (4, AssocLeft)
  OpAnd -> (5, AssocLeft)

opSymbol :: Notation -> BinOp -> String
opSymbol Unicode op = case op of
  OpAnd -> "∧"
  OpOr -> "∨"
  OpXor -> "⊕"
  OpImplies -> "→"
  OpIff -> "↔"
opSymbol Ascii op = case op of
  OpAnd -> "&"
  OpOr -> "|"
  OpXor -> "^"
  OpImplies -> "->"
  OpIff -> "<->"

notSymbol :: Notation -> String
notSymbol Unicode = "¬"
notSymbol Ascii = "!"

constSymbol :: Notation -> Bool -> String
constSymbol Unicode b = if b then "⊤" else "⊥"
constSymbol Ascii b = if b then "true" else "false"

-- | Precedence of negation; atoms bind tighter still.
notPrec :: Int
notPrec = 6

-- | Render a formula. Parentheses are minimal with one exception for
-- readability: ∧, ∨ and ⊕ are never mixed without parentheses, so
-- @(A ∧ B) ∨ C@ is printed instead of @A ∧ B ∨ C@.
pretty :: Notation -> Prop -> String
pretty n = go Nothing 0
  where
    go parent ctx p = case p of
      Const b -> constSymbol n b
      Var v -> v
      Not a -> notSymbol n ++ go Nothing notPrec a
      _ | Just (op, a, b) <- viewBinary p ->
            let (q, assoc) = opInfo op
                lctx = if assoc == AssocLeft then q else q + 1
                rctx = if assoc == AssocRight then q else q + 1
                s = go (Just op) lctx a ++ " " ++ opSymbol n op ++ " " ++ go (Just op) rctx b
             in if q < ctx || mixesJunctions parent op then "(" ++ s ++ ")" else s
      _ -> error "pretty: unreachable"

-- | Does a child with operator @op@ under @parent@ mix ∧, ∨ and ⊕?
mixesJunctions :: Maybe BinOp -> BinOp -> Bool
mixesJunctions (Just parent) op = parent /= op && junction parent && junction op
  where
    junction o = o `elem` [OpAnd, OpOr, OpXor]
mixesJunctions Nothing _ = False

-- | Unicode rendering, the default output notation.
prettyU :: Prop -> String
prettyU = pretty Unicode

-- | A rose tree of labels, used to draw syntax trees.
data Tree = Node String [Tree]

-- | Draw a tree with box-drawing characters.
renderTree :: Tree -> String
renderTree t = unlines (draw t)
  where
    draw (Node l cs) = l : drawChildren cs
    drawChildren [] = []
    drawChildren [c] = shift "└── " "    " (draw c)
    drawChildren (c : cs) = shift "├── " "│   " (draw c) ++ drawChildren cs
    shift first rest ls = zipWith (++) (first : repeat rest) ls

propTree :: Notation -> Prop -> Tree
propTree n p = case p of
  Const b -> Node (constSymbol n b) []
  Var v -> Node v []
  Not a -> Node (notSymbol n) [propTree n a]
  _ | Just (op, a, b) <- viewBinary p -> Node (opSymbol n op) [propTree n a, propTree n b]
  _ -> Node "?" []
