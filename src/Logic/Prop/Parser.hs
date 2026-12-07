-- | Recursive-descent parser for propositional formulas.
--
-- Grammar (EBNF), from lowest to highest precedence:
--
-- > formula  ::= implies { '↔' implies }      (right-associative)
-- > implies  ::= or { '→' or }                (right-associative)
-- > or       ::= xor { '∨' xor }              (left-associative)
-- > xor      ::= and { '⊕' and }              (left-associative)
-- > and      ::= unary { '∧' unary }          (left-associative)
-- > unary    ::= '¬' unary | atom
-- > atom     ::= identifier | '⊤' | '⊥' | '1' | '0' | '(' formula ')'
--
-- Every operator also has ASCII spellings; see "Logic.Lexer".
module Logic.Prop.Parser
  ( parseProp
  , propFormula
  ) where

import Control.Applicative ((<|>))
import Logic.Lexer
import Logic.Parser.Core
import Logic.Prop.Syntax

-- | Parse a complete propositional formula.
parseProp :: String -> Either Diagnostic Prop
parseProp = parseTokens (propFormula <* eof)

-- | The formula parser itself, without the end-of-input check.
propFormula :: Parser Prop
propFormula = iffLevel
  where
    iffLevel = chainr1 impLevel (Iff <$ token TIff)
    impLevel = chainr1 orLevel (Implies <$ token TImplies)
    orLevel = chainl1 xorLevel (Or <$ token TOr)
    xorLevel = chainl1 andLevel (Xor <$ token TXor)
    andLevel = chainl1 unary (And <$ token TAnd)
    unary = label "a formula" ((Not <$> (token TNot *> unary)) <|> atom)
    atom = constant <|> variable <|> parens
    constant = satisfy "a constant" $ \t -> case t of
      TTrue -> Just (Const True)
      TFalse -> Just (Const False)
      TInt 1 -> Just (Const True)
      TInt 0 -> Just (Const False)
      _ -> Nothing
    variable = satisfy "a variable" $ \t -> case t of
      TIdent v -> Just (Var v)
      _ -> Nothing
    parens = token TLParen *> propFormula <* token TRParen
