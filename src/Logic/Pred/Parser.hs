-- | Parser for predicate-logic formulas, terms and finite domains.
--
-- > formula    ::= implies { '↔' implies }            (right-assoc)
-- > implies    ::= or { '→' or }                      (right-assoc)
-- > or         ::= xor { '∨' xor }                    (left-assoc)
-- > xor        ::= and { '⊕' and }                    (left-assoc)
-- > and        ::= unary { '∧' unary }                (left-assoc)
-- > unary      ::= '¬' unary | quantified | atom
-- > quantified ::= ('∀' | '∃') binders ('.' | ':') formula
-- > binders    ::= ident { [','] ident } [ ('in' | '∈') domain ]
-- > atom       ::= '⊤' | '⊥' | term cmp term | ident '(' terms ')'
-- >              | '(' formula ')'      (predicates take at least one argument)
-- > term       ::= product { ('+' | '-') product }      (left-assoc)
-- > product    ::= factor { '*' factor }               (left-assoc)
-- > factor     ::= '-' factor | number | ident | '(' term ')'
-- > domain     ::= '{' [ item { ',' item } ] '}'
-- > item       ::= integer [ '..' integer ]
--
-- The body of a quantifier extends as far to the right as possible.
module Logic.Pred.Parser
  ( parseFormula
  , predFormula
  , term
  , domainP
  , integerP
  , identP
  ) where

import Control.Applicative (many, optional, (<|>))
import Logic.Lexer
import Logic.Parser.Core
import Logic.Pred.Syntax
import Logic.Prop.Syntax (BinOp (..))

parseFormula :: String -> Either Diagnostic Formula
parseFormula = parseTokens (predFormula <* eof)

predFormula :: Parser Formula
predFormula = iffLevel
  where
    iffLevel = chainr1 impLevel (FBin OpIff <$ token TIff)
    impLevel = chainr1 orLevel (FBin OpImplies <$ token TImplies)
    orLevel = chainl1 xorLevel (FBin OpOr <$ token TOr)
    xorLevel = chainl1 andLevel (FBin OpXor <$ token TXor)
    andLevel = chainl1 unary (FBin OpAnd <$ token TAnd)
    unary = label "a formula" ((FNot <$> (token TNot *> unary)) <|> quantified <|> atom)

    quantified = do
      q <- (Forall <$ token TForall) <|> (Exists <$ token TExists)
      x <- identP
      xs <- many (optional (token TComma) *> identP)
      dom <- optional ((token TIn) *> domainP)
      _ <- token TDot <|> token TColon
      body <- predFormula
      pure (foldr (\v b -> FQuant q v dom b) body (x : xs))

    atom = constant <|> comparison <|> application <|> parens
    constant = satisfy "a constant" $ \t -> case t of
      TTrue -> Just (FConst True)
      TFalse -> Just (FConst False)
      _ -> Nothing
    comparison = do
      a <- term
      op <- cmpOp
      FCmp op a <$> term
    application = do
      p <- identP
      token TLParen
      args <- sepBy1 term (token TComma)
      token TRParen
      pure (FPred p args)
    parens = token TLParen *> predFormula <* token TRParen

cmpOp :: Parser CmpOp
cmpOp = satisfy "a comparison" $ \t -> case t of
  TEq -> Just CEq
  TNeq -> Just CNeq
  TLt -> Just CLt
  TGt -> Just CGt
  TLe -> Just CLe
  TGe -> Just CGe
  _ -> Nothing

term :: Parser Term
term = chainl1 product' addOp
  where
    addOp = (TArith Add <$ token TPlus) <|> (TArith Sub <$ token TMinus)
    product' = chainl1 factor (TArith Mul <$ token TStar)
    factor =
      label "a term" $
        (TNeg <$> (token TMinus *> factor))
          <|> (TNum <$> natural)
          <|> (TVar <$> identP)
          <|> (token TLParen *> term <* token TRParen)

natural :: Parser Integer
natural = satisfy "a number" $ \t -> case t of
  TInt n -> Just n
  _ -> Nothing

-- | An optionally negative integer literal.
integerP :: Parser Integer
integerP = (negate <$> (token TMinus *> natural)) <|> natural

identP :: Parser Name
identP = satisfy "an identifier" $ \t -> case t of
  TIdent s -> Just s
  _ -> Nothing

-- | A finite set of integers: @{1, 2, 3}@, @{1..5}@ or a mix such as
-- @{-2..2, 10}@.
domainP :: Parser Domain
domainP = do
  token TLBrace
  items <- sepBy1 item (token TComma) <|> pure []
  token TRBrace
  pure (mkDomain (concat items))
  where
    item = do
      a <- integerP
      mb <- optional (token TDotDot *> integerP)
      pure (maybe [a] (\b -> [a .. b]) mb)
