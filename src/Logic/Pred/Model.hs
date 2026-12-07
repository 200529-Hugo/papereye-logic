-- | Finite models and the @.logic@ model-file format.
--
-- > # Comments start with '#'.
-- > domain = {1, 2, 3, 4, 5}
-- >
-- > predicate Even = {2, 4}               # extensional, unary
-- > predicate Less = {(1, 2), (2, 3)}     # extensional, binary
-- > predicate Gt(x, y) = x > y            # defined by a formula
-- >
-- > formula = forall x. Even(x) -> !Odd(x)
--
-- A file may contain several @formula@ statements; each is evaluated.
module Logic.Pred.Model
  ( PredDef (..)
  , Model (..)
  , emptyModel
  , parseModel
  , validateModel
  , validateClosedFormula
  , predicateArity
  ) where

import Control.Applicative (many, (<|>))
import Control.Monad (foldM, forM_, unless, when)
import Data.List (intercalate)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Logic.Lexer
import Logic.Parser.Core
import Logic.Pred.Parser
import Logic.Pred.Syntax

-- | How a predicate is interpreted.
data PredDef
  = Extensional (Maybe Int) (Set.Set [Integer])
  -- ^ The set of argument tuples for which the predicate holds. The arity
  -- is unknown only for the empty set.
  | Defined [Name] Formula
  -- ^ Parameters and a defining formula.
  deriving stock (Eq, Show)

data Model = Model
  { modelDomain :: Maybe Domain
  , modelPredicates :: Map.Map Name PredDef
  , modelPredicatePos :: Map.Map Name Pos
  -- ^ Where each predicate is defined, for error messages.
  , modelFormulas :: [(Pos, Formula)]
  }
  deriving stock (Eq, Show)

emptyModel :: Model
emptyModel = Model Nothing Map.empty Map.empty []

predicateArity :: PredDef -> Maybe Int
predicateArity (Extensional a _) = a
predicateArity (Defined ps _) = Just (length ps)

data Statement
  = SDomain Pos Domain
  | SPredicate Pos Name PredDef
  | SFormula Pos Formula

-- | Parse and validate a model file.
parseModel :: String -> Either Diagnostic Model
parseModel src = do
  stmts <- parseTokens (many statement <* eof) src
  model <- build stmts
  validateModel model
  pure model

statement :: Parser Statement
statement = label "a statement (domain, predicate or formula)" (domainS <|> predicateS <|> formulaS)
  where
    domainS = do
      p <- getPos
      token TDomain
      token TEq
      SDomain p <$> domainP
    formulaS = do
      p <- getPos
      token TFormula
      token TEq
      SFormula p <$> predFormula
    predicateS = do
      p <- getPos
      token TPredicate
      name <- identP
      defined p name <|> extensional p name
    defined p name = do
      token TLParen
      params <- sepBy1 identP (token TComma)
      token TRParen
      token TEq
      SPredicate p name . Defined params <$> predFormula
    extensional p name = do
      token TEq
      setPos <- getPos
      token TLBrace
      items <- sepBy1 element (token TComma) <|> pure []
      token TRBrace
      let tuples = concat items
          arities = Set.fromList (map length tuples)
      case Set.toList arities of
        [] -> pure (SPredicate p name (Extensional Nothing Set.empty))
        [a] -> pure (SPredicate p name (Extensional (Just a) (Set.fromList tuples)))
        _ -> failAt setPos ("predicate '" ++ name ++ "' mixes tuples of different lengths")
    -- an integer, a range a..b (unary) or a tuple (n-ary)
    element = tuple <|> rangeOrInt
    tuple = do
      token TLParen
      xs <- sepBy1 integerP (token TComma)
      token TRParen
      pure [xs]
    rangeOrInt = do
      a <- integerP
      (do token TDotDot; b <- integerP; pure [[x] | x <- [a .. b]]) <|> pure [[a]]

build :: [Statement] -> Either Diagnostic Model
build = go emptyModel
  where
    go m [] = Right m {modelFormulas = reverse (modelFormulas m)}
    go m (s : rest) = case s of
      SDomain p d -> case modelDomain m of
        Just _ -> Left (Diagnostic p "the domain is defined more than once")
        Nothing -> go m {modelDomain = Just d} rest
      SPredicate p name def
        | Map.member name (modelPredicates m) ->
            Left (Diagnostic p ("predicate '" ++ name ++ "' is defined more than once"))
        | otherwise ->
            go
              m { modelPredicates = Map.insert name def (modelPredicates m)
                , modelPredicatePos = Map.insert name p (modelPredicatePos m)
                }
              rest
      SFormula p f -> go m {modelFormulas = (p, f) : modelFormulas m} rest

-- | Check a model: there is a formula; every formula is closed; every
-- predicate exists and is used with its arity; every quantifier has a
-- domain; defined predicates only use their parameters and are not
-- (mutually) recursive.
validateModel :: Model -> Either Diagnostic ()
validateModel m = do
  when (null (modelFormulas m)) $
    Left (Diagnostic (Pos 1 1) "the model contains no 'formula' statement")
  forM_ (modelFormulas m) $ \(p, f) -> checkFormula m p Set.empty f
  forM_ (Map.toList (modelPredicates m)) $ \(name, def) -> case def of
    Defined params body -> do
      let p = predPos m name
          dups = Set.size (Set.fromList params) /= length params
      when dups $ Left (Diagnostic p ("predicate '" ++ name ++ "' repeats a parameter name"))
      checkFormula m p (Set.fromList params) body
    Extensional _ _ -> pure ()
  checkAcyclic m

-- | Validate a stand-alone closed formula against a model (used for
-- formulas given on the command line).
validateClosedFormula :: Model -> Formula -> Either Diagnostic ()
validateClosedFormula m = checkFormula m (Pos 1 1) Set.empty

checkFormula :: Model -> Pos -> Set.Set Name -> Formula -> Either Diagnostic ()
checkFormula m p allowed f = do
  let unbound = Set.toList (freeVars f `Set.difference` allowed)
  unless (null unbound) $
    Left (Diagnostic p ("unbound variable" ++ plural unbound ++ ": " ++ intercalate ", " unbound))
  forM_ (predicateUses f) $ \(name, arity) ->
    case Map.lookup name (modelPredicates m) of
      Nothing -> Left (Diagnostic p ("predicate '" ++ name ++ "' is not defined"))
      Just def -> case predicateArity def of
        Just a
          | a /= arity ->
              Left
                ( Diagnostic p
                    ( "predicate '" ++ name ++ "' expects " ++ show a ++ " argument"
                        ++ (if a == 1 then "" else "s") ++ " but is given " ++ show arity
                    )
                )
        _ -> pure ()
  when (modelDomain m == Nothing && hasUnboundedQuantifier f) $
    Left (Diagnostic p "a quantifier has no domain: add 'domain = {...}' or write 'forall x in {...}'")
  where
    plural xs = if length xs > 1 then "s" else ""

hasUnboundedQuantifier :: Formula -> Bool
hasUnboundedQuantifier f = case f of
  FQuant _ _ Nothing _ -> True
  FQuant _ _ (Just _) body -> hasUnboundedQuantifier body
  FNot a -> hasUnboundedQuantifier a
  FBin _ a b -> hasUnboundedQuantifier a || hasUnboundedQuantifier b
  _ -> False

-- | Defined predicates must not depend on themselves (directly or not), so
-- that evaluation terminates.
checkAcyclic :: Model -> Either Diagnostic ()
checkAcyclic m = () <$ foldM (visit [] Set.empty) Set.empty (Map.keys deps)
  where
    deps =
      Map.fromList
        [ (name, Set.toList (Set.fromList (map fst (predicateUses body))))
        | (name, Defined _ body) <- Map.toList (modelPredicates m)
        ]
    -- Depth-first search. 'done' holds predicates whose dependencies are
    -- known to be acyclic, so each predicate is expanded once; 'onPath' is
    -- the current path as a set (the list 'path' is only for the message).
    -- Every predicate and dependency edge costs O(log V): O((V + E) log V).
    visit path onPath done name
      | name `Set.member` onPath =
          Left
            ( Diagnostic
                (predPos m name)
                ("predicate definitions are recursive: " ++ intercalate " → " (reverse (name : takeWhile (/= name) path ++ [name])))
            )
      | name `Set.member` done = Right done
      | otherwise = do
          done' <- foldM (visit (name : path) (Set.insert name onPath)) done (Map.findWithDefault [] name deps)
          pure (Set.insert name done')

predPos :: Model -> Name -> Pos
predPos m name = Map.findWithDefault (Pos 1 1) name (modelPredicatePos m)
