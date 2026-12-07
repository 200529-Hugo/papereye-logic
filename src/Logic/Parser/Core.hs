-- | A minimal, self-written parser-combinator library over located tokens.
--
-- Design:
--
-- * Full backtracking: @p '<|>' q@ runs @q@ on the original input when @p@
--   fails, wherever @p@ failed. Grammars in this project are small, so the
--   simplicity is worth the (bounded) extra work.
-- * Furthest-failure error reporting: when every alternative fails, the
--   error that got furthest into the input wins; failures at the same
--   position merge their lists of expected items. This yields messages such
--   as @unexpected ')', expected a formula@.
module Logic.Parser.Core
  ( Parser
  , ParseError (..)
  , runParser
  , parseTokens
  , toDiagnostic
  , satisfy
  , token
  , peek
  , getPos
  , eof
  , label
  , failAt
  , sepBy1
  , chainl1
  , chainr1
  ) where

import Control.Applicative (Alternative (..))
import Data.List (intercalate, nub)
import Logic.Lexer

-- | A parse failure: where it happened, what was found, what was expected.
data ParseError = ParseError
  { pePos :: !Pos
  , peFound :: String
  , peExpected :: [String]
  , peCustom :: Maybe String
  }
  deriving stock (Eq, Show)

-- | A successful reply keeps the furthest failure seen on the way (if any),
-- so that a later error can still be reported from the deepest point the
-- parser reached. This is what makes furthest-failure reporting work across
-- backtracking.
data Reply a = Ok a [Located] (Maybe ParseError) | Err ParseError

newtype Parser a = Parser {unParser :: [Located] -> Reply a}

instance Functor Parser where
  fmap f (Parser p) = Parser $ \ts -> case p ts of
    Ok a rest h -> Ok (f a) rest h
    Err e -> Err e

instance Applicative Parser where
  pure a = Parser (\ts -> Ok a ts Nothing)
  pf <*> pa = do
    f <- pf
    f <$> pa

instance Monad Parser where
  Parser p >>= k = Parser $ \ts -> case p ts of
    Err e -> Err e
    Ok a rest h -> case unParser (k a) rest of
      Err e -> Err (mergeHint h e)
      Ok b rest' h' -> Ok b rest' (mergeMaybe h h')

instance Alternative Parser where
  empty = Parser $ \ts -> Err (errorAt ts [])
  Parser p <|> Parser q = Parser $ \ts -> case p ts of
    ok@Ok {} -> ok
    Err e1 -> case q ts of
      Ok b rest h -> Ok b rest (Just (mergeHint h e1))
      Err e2 -> Err (merge e1 e2)

-- | Combine an earlier hint with an actual failure. A custom (semantic)
-- error is raised only after its construct parsed successfully, so it
-- always wins over a syntactic hint.
mergeHint :: Maybe ParseError -> ParseError -> ParseError
mergeHint Nothing e = e
mergeHint (Just h) e
  | Just _ <- peCustom e = e
  | otherwise = merge h e

mergeMaybe :: Maybe ParseError -> Maybe ParseError -> Maybe ParseError
mergeMaybe Nothing b = b
mergeMaybe a Nothing = a
mergeMaybe (Just a) (Just b) = Just (merge a b)

merge :: ParseError -> ParseError -> ParseError
merge e1 e2 = case compare (pePos e1) (pePos e2) of
  GT -> e1
  LT -> e2
  EQ ->
    e1 { peExpected = nub (peExpected e1 ++ peExpected e2)
       , peCustom = maybe (peCustom e2) Just (peCustom e1)
       }

errorAt :: [Located] -> [String] -> ParseError
errorAt ts expected = case ts of
  (Located p t : _) -> ParseError p (describeToken t) expected Nothing
  [] -> ParseError (Pos 1 1) (describeToken TEOF) expected Nothing

-- | Run a parser, returning the result and the remaining tokens.
runParser :: Parser a -> [Located] -> Either ParseError (a, [Located])
runParser (Parser p) ts = case p ts of
  Ok a rest _ -> Right (a, rest)
  Err e -> Left e

-- | Lex and parse a complete input with the given parser (which should end
-- with 'eof').
parseTokens :: Parser a -> String -> Either Diagnostic a
parseTokens p src = do
  ts <- tokenize src
  either (Left . toDiagnostic) (Right . fst) (runParser p ts)

-- | Turn a parse error into a positioned, human-readable diagnostic.
toDiagnostic :: ParseError -> Diagnostic
toDiagnostic (ParseError p found expected custom) = Diagnostic p msg
  where
    msg = case custom of
      Just m -> m
      Nothing -> "unexpected " ++ found ++ expectation
    expectation = case expected of
      [] -> ""
      xs -> ", expected " ++ orList xs
    orList [x] = x
    orList xs = intercalate ", " (init xs) ++ " or " ++ last xs

-- | Consume one token if the function accepts it. The description names the
-- expected item in error messages.
satisfy :: String -> (Token -> Maybe a) -> Parser a
satisfy what f = Parser $ \ts -> case ts of
  (Located _ t : rest) | Just a <- f t -> Ok a rest Nothing
  _ -> Err (errorAt ts [what])

-- | Consume exactly the given token.
token :: Token -> Parser ()
token t = satisfy (describeToken t) (\t' -> if t == t' then Just () else Nothing)

-- | Look at the next token without consuming it.
peek :: Parser Token
peek = Parser $ \ts -> case ts of
  (Located _ t : _) -> Ok t ts Nothing
  [] -> Ok TEOF ts Nothing

-- | The position of the next token.
getPos :: Parser Pos
getPos = Parser $ \ts -> case ts of
  (Located p _ : _) -> Ok p ts Nothing
  [] -> Ok (Pos 1 1) ts Nothing

eof :: Parser ()
eof = token TEOF

-- | Replace the expected-items list of a failure that happened at the very
-- start of this parser by a single, more meaningful name.
label :: String -> Parser a -> Parser a
label name (Parser p) = Parser $ \ts -> case p ts of
  Err e
    | pePos e == startPos ts -> Err e {peExpected = [name]}
  r -> r
  where
    startPos (Located pos _ : _) = pos
    startPos [] = Pos 1 1

-- | Fail with a custom message at a given position.
failAt :: Pos -> String -> Parser a
failAt p msg = Parser $ \_ -> Err (ParseError p "" [] (Just msg))

sepBy1 :: Parser a -> Parser sep -> Parser [a]
sepBy1 p sep = (:) <$> p <*> many (sep *> p)

-- | Left-associative chain: @a op b op c = (a op b) op c@.
chainl1 :: Parser a -> Parser (a -> a -> a) -> Parser a
chainl1 p op = p >>= rest
  where
    rest acc = (do f <- op; b <- p; rest (f acc b)) <|> pure acc

-- | Right-associative chain: @a op b op c = a op (b op c)@.
chainr1 :: Parser a -> Parser (a -> a -> a) -> Parser a
chainr1 p op = do
  a <- p
  (do f <- op; b <- chainr1 p op; pure (f a b)) <|> pure a
