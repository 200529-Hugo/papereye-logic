-- | Hand-written lexer shared by the propositional parser, the predicate
-- logic parser and the model-file parser.
--
-- The lexer accepts both ASCII and Unicode spellings of every operator, so
-- @A & !B -> C@ and @A ∧ ¬B → C@ produce the same token stream. Every token
-- carries its source position (line and column, both 1-based, counted in
-- Unicode code points) so that later stages can report precise errors.
module Logic.Lexer
  ( Pos (..)
  , Token (..)
  , Located (..)
  , Diagnostic (..)
  , tokenize
  , describeToken
  , renderDiagnostic
  ) where

import Data.Char (isAlpha, isAlphaNum, isDigit, isSpace)
import Data.List (isPrefixOf)
import Data.Maybe (fromMaybe)

-- | A source position: 1-based line and column.
data Pos = Pos { posLine :: !Int, posCol :: !Int }
  deriving stock (Eq, Ord, Show)

-- | An error with a position and a human-readable message.
data Diagnostic = Diagnostic { diagPos :: !Pos, diagMessage :: String }
  deriving stock (Eq, Show)

data Token
  = TIdent String
  | TInt Integer
  -- connectives
  | TNot | TAnd | TOr | TXor | TImplies | TIff
  | TTrue | TFalse
  -- quantifiers
  | TForall | TExists | TIn
  -- punctuation
  | TLParen | TRParen | TLBrace | TRBrace | TComma | TDot | TDotDot | TColon
  -- arithmetic and comparisons
  | TPlus | TMinus | TStar
  | TEq | TNeq | TLt | TGt | TLe | TGe
  -- model-file keywords
  | TDomain | TPredicate | TFormula
  | TEOF
  deriving stock (Eq, Show)

-- | A token together with the position of its first character.
data Located = Located { locPos :: !Pos, locTok :: !Token }
  deriving stock (Eq, Show)

-- | How a token is named in error messages.
describeToken :: Token -> String
describeToken t = case t of
  TIdent s   -> "identifier '" ++ s ++ "'"
  TInt n     -> "number " ++ show n
  TNot       -> "'¬'"
  TAnd       -> "'∧'"
  TOr        -> "'∨'"
  TXor       -> "'⊕'"
  TImplies   -> "'→'"
  TIff       -> "'↔'"
  TTrue      -> "'true'"
  TFalse     -> "'false'"
  TForall    -> "'forall'"
  TExists    -> "'exists'"
  TIn        -> "'in'"
  TLParen    -> "'('"
  TRParen    -> "')'"
  TLBrace    -> "'{'"
  TRBrace    -> "'}'"
  TComma     -> "','"
  TDot       -> "'.'"
  TDotDot    -> "'..'"
  TColon     -> "':'"
  TPlus      -> "'+'"
  TMinus     -> "'-'"
  TStar      -> "'*'"
  TEq        -> "'='"
  TNeq       -> "'≠'"
  TLt        -> "'<'"
  TGt        -> "'>'"
  TLe        -> "'≤'"
  TGe        -> "'≥'"
  TDomain    -> "'domain'"
  TPredicate -> "'predicate'"
  TFormula   -> "'formula'"
  TEOF       -> "end of input"

-- | Multi-character and single-character symbols, longest first so that
-- maximal munch is a simple prefix test.
symbols :: [(String, Token)]
symbols =
  [ ("<->", TIff), ("<=>", TIff)
  , ("->", TImplies), ("=>", TImplies)
  , ("<=", TLe), (">=", TGe), ("!=", TNeq), ("/=", TNeq), ("==", TEq)
  , ("/\\", TAnd), ("\\/", TOr), ("&&", TAnd), ("||", TOr)
  , ("..", TDotDot)
  , ("!", TNot), ("~", TNot), ("¬", TNot)
  , ("&", TAnd), ("∧", TAnd)
  , ("|", TOr), ("∨", TOr)
  , ("^", TXor), ("⊕", TXor)
  , ("→", TImplies), ("⇒", TImplies)
  , ("↔", TIff), ("⇔", TIff)
  , ("⊤", TTrue), ("⊥", TFalse)
  , ("∀", TForall), ("∃", TExists), ("∈", TIn)
  , ("(", TLParen), (")", TRParen), ("{", TLBrace), ("}", TRBrace)
  , (",", TComma), (".", TDot), (":", TColon)
  , ("+", TPlus), ("-", TMinus), ("*", TStar), ("·", TStar)
  , ("=", TEq), ("≠", TNeq), ("<", TLt), (">", TGt), ("≤", TLe), ("≥", TGe)
  ]

keywords :: [(String, Token)]
keywords =
  [ ("true", TTrue), ("false", TFalse), ("T", TTrue), ("F", TFalse)
  , ("forall", TForall), ("exists", TExists), ("in", TIn)
  , ("domain", TDomain), ("predicate", TPredicate), ("formula", TFormula)
  ]

-- | Split source text into located tokens, always ending with 'TEOF'.
-- @#@ starts a comment that runs to the end of the line.
tokenize :: String -> Either Diagnostic [Located]
tokenize = go (Pos 1 1)
  where
    go p [] = Right [Located p TEOF]
    go p s@(c : cs)
      | c == '\n' = go (Pos (posLine p + 1) 1) cs
      | isSpace c = go (advance 1 p) cs
      | c == '#' = go p (dropWhile (/= '\n') s)
      | isDigit c =
          let (ds, rest) = span isDigit s
           in (Located p (TInt (read ds)) :) <$> go (advance (length ds) p) rest
      | isIdentStart c =
          let (w, rest) = span isIdentChar s
              tok = fromMaybe (TIdent w) (lookup w keywords)
           in (Located p tok :) <$> go (advance (length w) p) rest
      | otherwise = case matchSymbol s of
          Just (len, tok) -> (Located p tok :) <$> go (advance len p) (drop len s)
          Nothing -> Left (Diagnostic p ("unexpected character '" ++ [c] ++ "'"))
    advance n (Pos l col) = Pos l (col + n)

    matchSymbol s =
      case [ (length sym, tok) | (sym, tok) <- symbols, sym `isPrefixOf` s ] of
        (m : _) -> Just m
        [] -> Nothing

isIdentStart :: Char -> Bool
isIdentStart c = isAlpha c || c == '_'

isIdentChar :: Char -> Bool
isIdentChar c = isAlphaNum c || c == '_' || c == '\''

-- | Render a diagnostic against the source it came from, with a caret
-- under the offending column.
renderDiagnostic :: String -> Diagnostic -> String
renderDiagnostic src (Diagnostic (Pos l c) msg) =
  unlines $
    [ "line " ++ show l ++ ", column " ++ show c ++ ": " ++ msg ]
      ++ case drop (l - 1) (lines src) of
        (srcLine : _) -> ["  " ++ srcLine, "  " ++ replicate (c - 1) ' ' ++ "^"]
        [] -> ["  (end of input)"]
