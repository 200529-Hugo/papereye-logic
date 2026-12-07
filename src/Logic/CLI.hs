-- | The command-line interface. 'runCli' is pure apart from reading files
-- and the clock, and returns its output instead of printing it, so the
-- test suite can check complete command outputs.
module Logic.CLI
  ( Output (..)
  , runCli
  , main'
  , usage
  ) where

import Control.Exception (IOException, evaluate, try)
import Control.Monad (when)
import Data.Word (Word64)
import Data.Char (isDigit, toLower)
import Data.List (intercalate, isPrefixOf, isSuffixOf)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import GHC.Clock (getMonotonicTimeNSec)
import Logic.Bench
import Logic.Lexer (Diagnostic (..), renderDiagnostic)
import Logic.Pred.Eval
import Logic.Pred.Model
import Logic.Pred.Parser (parseFormula)
import Logic.Pred.Pretty
import Logic.Pred.Syntax
import Logic.Prop.Eval
import Logic.Prop.NormalForm
import Logic.Prop.Parser (parseProp)
import Logic.Prop.Pretty
import Logic.Prop.Semantics
import Logic.Prop.Simplify
import Logic.Prop.Syntax
import Logic.Prop.TruthTable
import Logic.Prop.Tseitin
import Logic.SAT.BruteForce
import Logic.SAT.CNF hiding (Model)
import Logic.SAT.DPLL
import Logic.SAT.Dimacs
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStr, hSetEncoding, stderr, stdout, utf8)
import Text.Printf (printf)

-- | What a command prints and its exit code (0 success, 1 invalid input,
-- 2 usage error).
data Output = Output
  { outStdout :: String
  , outStderr :: String
  , outCode :: Int
  }
  deriving stock (Eq, Show)

main' :: IO ()
main' = do
  hSetEncoding stdout utf8
  hSetEncoding stderr utf8
  args <- getArgs
  Output o e c <- runCli args
  putStr o
  hPutStr stderr e
  exitWith (if c == 0 then ExitSuccess else ExitFailure c)

version :: String
version = "0.1.0.0"

usage :: String
usage =
  unlines
    [ "PaperEye Logic " ++ version ++ ": a propositional and predicate logic engine."
    , ""
    , "Usage: papereye-logic <command> [arguments] [options]"
    , ""
    , "Propositional logic:"
    , "  analyze EXPR                  Summary: variables, simplification, satisfiability"
    , "  parse EXPR [--tree]           Validate and show the formula (also predicate logic)"
    , "  evaluate EXPR [VAR=VALUE...]  Evaluate under an assignment (VALUE: 1/0/true/false)"
    , "  table EXPR [--max-vars N]     Truth table (default limit 16 variables)"
    , "  equiv EXPR1 EXPR2             Equivalence check with counterexample"
    , "  simplify EXPR [--steps]       Simplify, optionally showing every rewrite"
    , "  nnf EXPR                      Negation normal form"
    , "  cnf EXPR [--tseitin] [--dimacs]  Conjunctive normal form"
    , "  dnf EXPR                      Disjunctive normal form"
    , "  sat EXPR | sat --dimacs FILE  Satisfiability"
    , "      [--solver brute|dpll] [--heuristic first|occurrences|moms|jw]"
    , "      [--no-pure] [--naive-cnf] [--stats]"
    , ""
    , "Predicate logic over finite domains:"
    , "  evaluate FILE.logic           Evaluate the formulas of a model file"
    , "  evaluate \"forall x in {1..5}. x + 1 > x\"   Closed formula with explicit domains"
    , ""
    , "Experiments:"
    , "  bench EXPERIMENT [options]    CSV on standard output; experiments:"
    ]
    ++ unlines ["      " ++ n ++ ": " ++ d | (n, d) <- experimentNames]
    ++ unlines
      [ "      options: --seed N --instances N --repeats N --vars N --max-vars N"
      , "               --brute-max-vars N --max-holes N --max-pairs N"
      , "               --solvers brute,dpll-moms,dpll-first,..."
      , ""
      , "Global options: --ascii (ASCII output), --help, --version"
      , ""
      , "Operators: ! ~ ¬  & ∧  | ∨  ^ ⊕  -> →  <-> ↔  true/T/⊤  false/F/⊥"
      , "Quantifiers: forall/∀ exists/∃ x [in/∈ {1..5}] . body"
      ]

-- Argument handling --------------------------------------------------------

data Args = Args
  { aPositional :: [String]
  , aFlags :: Set.Set String
  , aOptions :: Map.Map String String
  }

-- | Options that take a value (as @--key value@ or @--key=value@). This
-- depends on the command: @sat --dimacs FILE@ reads a file, while
-- @cnf --dimacs@ is a flag that selects the output format.
valueOptions :: String -> [String]
valueOptions cmd = case cmd of
  "sat" -> ["solver", "heuristic", "dimacs"]
  "table" -> ["max-vars"]
  "bench" ->
    [ "seed", "instances", "repeats", "vars", "max-vars", "brute-max-vars"
    , "max-holes", "max-pairs", "solvers" ]
  _ -> []

parseArgs :: [String] -> Either String Args
parseArgs raw = go (Args [] Set.empty Map.empty) raw
  where
    cmd = case filter (not . ("-" `isPrefixOf`)) raw of
      (c : _) -> c
      [] -> ""
    go acc [] = Right acc {aPositional = reverse (aPositional acc)}
    go acc (x : xs)
      | "--" `isPrefixOf` x && length x > 2 =
          let body = drop 2 x
              (key, rest) = break (== '=') body
           in if key `elem` valueOptions cmd
                then case rest of
                  ('=' : v) -> go acc {aOptions = Map.insert key v (aOptions acc)} xs
                  _ -> case xs of
                    (v : xs') -> go acc {aOptions = Map.insert key v (aOptions acc)} xs'
                    [] -> Left ("option --" ++ key ++ " needs a value")
                else go acc {aFlags = Set.insert body (aFlags acc)} xs
      | x == "-h" = go acc {aFlags = Set.insert "help" (aFlags acc)} xs
      | otherwise = go acc {aPositional = x : aPositional acc} xs

flag :: String -> Args -> Bool
flag f a = f `Set.member` aFlags a

option :: String -> Args -> Maybe String
option k a = Map.lookup k (aOptions a)

-- Output helpers -------------------------------------------------------------

ok :: String -> IO Output
ok s = pure (Output s "" 0)

inputError :: String -> IO Output
inputError msg = pure (Output "" ("Error: " ++ msg ++ "\n") 1)

usageError :: String -> IO Output
usageError msg = pure (Output "" ("Error: " ++ msg ++ "\nRun 'papereye-logic --help' for usage.\n") 2)

diagError :: String -> Diagnostic -> IO Output
diagError src d = pure (Output "" ("Error: " ++ renderDiagnostic src d) 1)

yesNo :: Bool -> String
yesNo b = if b then "Yes" else "No"

showBool :: Bool -> String
showBool b = if b then "True" else "False"

assignmentLines :: Assignment -> [String]
assignmentLines env = ["  " ++ v ++ " = " ++ showBool b | (v, b) <- Map.toList env]

-- Dispatch -------------------------------------------------------------------

runCli :: [String] -> IO Output
runCli raw = case parseArgs raw of
  Left err -> usageError err
  Right args
    | flag "help" args -> ok usage
    | flag "version" args -> ok ("papereye-logic " ++ version ++ "\n")
    | otherwise -> case aPositional args of
        [] -> ok usage
        (cmd : rest) -> command cmd rest args

command :: String -> [String] -> Args -> IO Output
command cmd rest args =
  case unknownFlags of
    (f : _) -> usageError ("unknown option --" ++ f ++ " for '" ++ cmd ++ "'")
    [] -> case (cmd, rest) of
      ("help", _) -> ok usage
      ("analyze", [e]) -> withProp e (pure . analyze n)
      ("parse", [e]) -> parseCmd n (flag "tree" args) e
      ("evaluate", e : assigns) -> evaluateCmd n e assigns
      ("table", [e]) -> withProp e (tableCmd n args)
      ("equiv", [e1, e2]) -> withProp e1 (\p -> withProp e2 (pure . equivCmd n p))
      ("simplify", [e]) -> withProp e (pure . simplifyCmd n (flag "steps" args))
      ("nnf", [e]) -> withProp e (\p -> ok (render "NNF" (toNNF p) p))
      ("cnf", [e]) -> withProp e (pure . cnfCmd n args)
      ("dnf", [e]) -> withProp e (\p -> ok (render "DNF" (toDNF p) p ++ "Cubes: " ++ show (length (cubesOf p)) ++ "\n"))
      ("sat", _) -> satCmd n rest args
      ("bench", [ex]) -> benchCmd ex args
      ("bench", []) -> usageError "bench needs an experiment name"
      _
        | cmd `elem` map fst commandFlags -> usageError ("wrong number of arguments for '" ++ cmd ++ "'")
        | otherwise -> usageError ("unknown command '" ++ cmd ++ "'")
  where
    n = if flag "ascii" args then Ascii else Unicode
    allowed = maybe [] id (lookup cmd commandFlags) ++ ["ascii"]
    unknownFlags =
      [f | f <- Set.toList (aFlags args) ++ Map.keys (aOptions args), f `notElem` allowed]
    render label q p = "Expression: " ++ pretty n p ++ "\n" ++ label ++ ": " ++ pretty n q ++ "\n"

-- | Flags and options each command accepts.
commandFlags :: [(String, [String])]
commandFlags =
  [ ("help", [])
  , ("analyze", [])
  , ("parse", ["tree"])
  , ("evaluate", [])
  , ("table", ["max-vars"])
  , ("equiv", [])
  , ("simplify", ["steps"])
  , ("nnf", [])
  , ("cnf", ["tseitin", "dimacs"])
  , ("dnf", [])
  , ("sat", ["solver", "heuristic", "no-pure", "naive-cnf", "stats", "dimacs"])
  , ( "bench"
    , [ "seed", "instances", "repeats", "vars", "max-vars", "brute-max-vars"
      , "max-holes", "max-pairs", "solvers" ] )
  ]

withProp :: String -> (Prop -> IO Output) -> IO Output
withProp src k = either (diagError src) k (parseProp src)

-- | A non-negative decimal number that fits in an 'Int'.
readNat :: String -> Maybe Int
readNat v
  | not (null v), all isDigit v, (read v :: Integer) <= fromIntegral (maxBound :: Int) = Just (read v)
  | otherwise = Nothing

-- | Brute force refuses more variables than this on the command line.
bruteForceLimit :: Int
bruteForceLimit = 30

-- Deciding satisfiability ----------------------------------------------------

-- | Formulas with at most this many variables are decided by enumeration
-- (deterministic: the first model in truth-table order); larger ones by
-- DPLL on the Tseitin CNF.
enumerationLimit :: Int
enumerationLimit = 20

-- | A model of the formula over its own variables, if one exists.
findModel :: Prop -> Maybe Assignment
findModel p
  | length (variables p) <= enumerationLimit = firstModel p
  | otherwise = fst (dpllOnProp defaultConfig False p)

-- | Run DPLL on a formula via the Tseitin (default) or distribution CNF.
dpllOnProp :: DPLLConfig -> Bool -> Prop -> (Maybe Assignment, Stats)
dpllOnProp cfg naive p =
  let vs = variables p
      cls = if naive then clausesOf p else tsClauses (tseitin p)
      (cnf, enc) = encodeClauses vs cls
      r = dpllWith cfg cnf
   in (decodeModel enc vs <$> srModel r, srStats r)

-- Commands -------------------------------------------------------------------

analyze :: Notation -> Prop -> Output
analyze n p = Output (unlines ls) "" 0
  where
    vs = variables p
    model = findModel p
    counter = findModel (Not p)
    sat = maybe False (const True) model
    taut = maybe True (const False) counter
    -- assignments over all variables of p, also those the model leaves out
    full env = Map.union env (Map.fromList [(v, False) | v <- vs])
    ls =
      [ "Expression: " ++ pretty n p
      , "Variables: " ++ (if null vs then "(none)" else intercalate ", " vs)
      , "Simplified: " ++ pretty n (simplify p)
      , ""
      , "Satisfiable: " ++ yesNo sat
      , "Tautology: " ++ yesNo taut
      , "Contradiction: " ++ yesNo (not sat)
      ]
        ++ maybe [] (\m -> ["", "Satisfying assignment:"] ++ orNone (assignmentLines (full m))) model
        ++ maybe [] (\m -> ["", "Falsifying assignment:"] ++ orNone (assignmentLines (full m))) counter
    orNone [] = ["  (no variables)"]
    orNone xs = xs

parseCmd :: Notation -> Bool -> String -> IO Output
parseCmd n tree src = case parseProp src of
  Right p ->
    ok . unlines $
      [ "Formula: " ++ pretty n p
      , "Kind: propositional"
      , "Variables: " ++ listOrNone (variables p)
      , "Size: " ++ show (size p) ++ (if size p == 1 then " node" else " nodes") ++ ", depth " ++ show (depth p)
      ]
        ++ (if tree then ["", init (renderTree (propTree n p))] else [])
  Left propErr -> case parseFormula src of
    Right f ->
      ok . unlines $
        [ "Formula: " ++ prettyFormula n f
        , "Kind: predicate logic"
        , "Free variables: " ++ listOrNone (Set.toList (freeVars f))
        , "Predicates: " ++ listOrNone [p ++ "/" ++ show k | (p, k) <- Set.toList (Set.fromList (predicateUses f))]
        , "Quantifier depth: " ++ show (quantifierDepth f)
        ]
          ++ (if tree then ["", init (renderTree (formulaTree n f))] else [])
    Left predErr -> diagError src (furthest propErr predErr)

listOrNone :: [String] -> String
listOrNone [] = "(none)"
listOrNone xs = intercalate ", " xs

-- | Of two parse errors, report the one that got further into the input.
furthest :: Diagnostic -> Diagnostic -> Diagnostic
furthest a b = if diagPos b > diagPos a then b else a

-- | @evaluate@ reads a model file when the argument ends in @.logic@, or
-- when it is neither a valid formula nor followed by assignments but names
-- an existing file. Everything else is an expression.
evaluateCmd :: Notation -> String -> [String] -> IO Output
evaluateCmd n target assigns
  | ".logic" `isSuffixOf` target =
      if null assigns
        then evaluateFile n target
        else usageError "assignments only apply to propositional formulas, not to model files"
  | otherwise = case (parseProp target, parseFormula target) of
      (Right p, _) -> evaluateProp p
      (Left _, Right f)
        | not (null assigns) -> usageError "assignments only apply to propositional formulas"
        | otherwise -> case validateClosedFormula emptyModel f of
            Left d -> pure (Output "" ("Error: " ++ diagMessage d ++ "\n") 1)
            Right () -> ok (unlines (formulaBlock n emptyModel f))
      (Left propErr, Left predErr) -> do
        isFile <- if null assigns then fileExists target else pure False
        if isFile then evaluateFile n target else diagError target (furthest propErr predErr)
  where
    evaluateProp p = case mapM parseAssign assigns of
      Left bad -> usageError ("cannot read assignment '" ++ bad ++ "' (use VAR=1 or VAR=0)")
      Right pairs
        | (d : _) <- duplicates (map fst pairs) -> usageError ("'" ++ d ++ "' is assigned more than once")
        | (x : _) <- [x | (x, _) <- pairs, x `notElem` variables p] ->
            usageError ("'" ++ x ++ "' does not occur in the expression")
        | otherwise -> case eval (Map.fromList pairs) p of
            Left missing -> inputError ("no value for " ++ intercalate ", " missing)
            Right v ->
              ok . unlines $
                [ "Expression: " ++ pretty n p
                , "Assignment: " ++ (if null pairs then "(none)" else intercalate ", " [x ++ " = " ++ showBool b | (x, b) <- Map.toList (Map.fromList pairs)])
                , "Result: " ++ showBool v
                ]
    duplicates xs = [x | (i, x) <- zip [0 :: Int ..] xs, x `elem` take i xs]

parseAssign :: String -> Either String (Var, Bool)
parseAssign s = case break (== '=') s of
  (v, '=' : val)
    | not (null v), Just b <- lookup (map toLower val) values -> Right (v, b)
  _ -> Left s
  where
    values = [("1", True), ("0", False), ("true", True), ("false", False), ("t", True), ("f", False)]

fileExists :: FilePath -> IO Bool
fileExists path = do
  r <- try (readFile path >>= evaluate . length) :: IO (Either IOException Int)
  pure (either (const False) (const True) r)

readInput :: FilePath -> (String -> IO Output) -> IO Output
readInput path k = do
  r <- try (readFile path >>= \s -> evaluate (length s) >> pure s) :: IO (Either IOException String)
  case r of
    Left e -> inputError ("cannot read " ++ path ++ ": " ++ show e)
    Right s -> k s

evaluateFile :: Notation -> FilePath -> IO Output
evaluateFile n path = readInput path $ \src -> case parseModel src of
  Left d -> pure (Output "" ("Error in " ++ path ++ ", " ++ renderDiagnostic src d) 1)
  Right m ->
    ok . unlines $
      maybe [] (\d -> ["Domain size: " ++ show (length d)]) (modelDomain m)
        ++ intercalate [""] [formulaBlock n m f | (_, f) <- modelFormulas m]

formulaBlock :: Notation -> Logic.Pred.Model.Model -> Formula -> [String]
formulaBlock n m f =
  [ "Formula: " ++ prettyFormula n f
  , "Result: " ++ showBool (exValue ex)
  ]
    ++ [ (if exValue ex then "Witness: " else "Counterexample: ")
           ++ intercalate ", " [x ++ " = " ++ show v | (_, x, v) <- exBindings ex]
       | not (null (exBindings ex))
       ]
  where
    ex = explain m f

tableCmd :: Notation -> Args -> Prop -> IO Output
tableCmd n args p = case maybe (Just 16) readNat (option "max-vars" args) of
  Nothing -> usageError "--max-vars needs a non-negative number"
  Just limit
    | k > limit ->
        inputError
          ( "the truth table would have 2^" ++ show k ++ " rows; raise --max-vars or use 'sat'" )
    | otherwise ->
        let tt = truthTable p
            trues = length (filter snd (ttRows tt))
         in ok
              ( renderTruthTable (n == Ascii) (pretty n p) tt
                  ++ "\nTrue in " ++ show trues ++ " of " ++ show (length (ttRows tt)) ++ " rows.\n"
              )
  where
    k = length (variables p)

equivCmd :: Notation -> Prop -> Prop -> Output
equivCmd n p q = Output (unlines ls) "" 0
  where
    vs = Set.toList (Set.fromList (variables p ++ variables q))
    diff = findModel (Xor p q)
    full env = Map.union env (Map.fromList [(v, False) | v <- vs])
    ls =
      [ "Left: " ++ pretty n p
      , "Right: " ++ pretty n q
      , "Equivalent: " ++ yesNo (maybe True (const False) diff)
      ]
        ++ case diff of
          Nothing -> []
          Just env ->
            let e = full env
             in ["", "Counterexample:"]
                  ++ assignmentLines e
                  ++ [ "  left is " ++ showBool (evalTotal e p) ++ ", right is " ++ showBool (evalTotal e q) ]

simplifyCmd :: Notation -> Bool -> Prop -> Output
simplifyCmd n steps p = Output (unlines ls) "" 0
  where
    ls =
      ["Expression: " ++ pretty n p]
        ++ (if steps then concat (zipWith stepLines [1 :: Int ..] (simplifySteps p)) else [])
        ++ ["Simplified: " ++ pretty n (simplify p)]
    stepLines i s =
      [ "  " ++ show i ++ ". " ++ ruleName (stepRule s) ++ ": "
          ++ pretty n (stepRedex s) ++ " becomes " ++ pretty n (stepContractum s)
      , "     " ++ pretty n (stepResult s)
      ]

cnfCmd :: Notation -> Args -> Prop -> Output
cnfCmd n args p
  | flag "dimacs" args =
      let (cls, extra) =
            if flag "tseitin" args
              then let t = tseitin p in (tsClauses t, tsFreshVars t)
              else (clausesOf p, [])
          (cnf, enc) = encodeClauses (variables p) cls
          names = [show i ++ " = " ++ v | (i, v) <- IntMap.toList (encName enc)]
       in Output
            (renderDimacs (("PaperEye Logic: " ++ pretty Ascii p) : names ++ ["auxiliary: " ++ unwords extra | not (null extra)]) cnf)
            ""
            0
  | flag "tseitin" args =
      let t = tseitin p
       in Output
            ( unlines
                [ "Expression: " ++ pretty n p
                , "Tseitin CNF: " ++ pretty n (clausesToProp (tsClauses t))
                , "Clauses: " ++ show (length (tsClauses t))
                , "Auxiliary variables: " ++ listOrNone (tsFreshVars t)
                , "Note: equisatisfiable with the expression, not equivalent."
                ]
            )
            ""
            0
  | otherwise =
      let cls = clausesOf p
       in Output
            ( unlines
                [ "Expression: " ++ pretty n p
                , "CNF: " ++ pretty n (clausesToProp cls)
                , "Clauses: " ++ show (length cls)
                ]
            )
            ""
            0

satCmd :: Notation -> [String] -> Args -> IO Output
satCmd n rest args = case (option "solver" args, option "heuristic" args) of
  (Just s, _) | s `notElem` ["brute", "dpll"] -> usageError ("unknown solver '" ++ s ++ "' (use brute or dpll)")
  (_, Just h) | Nothing <- parseHeuristic h -> usageError ("unknown heuristic '" ++ h ++ "' (use first, occurrences, moms or jw)")
  _ -> case (option "dimacs" args, rest) of
    (Just path, []) -> readInput path (satDimacs path)
    (Nothing, [e]) -> withProp e satProp
    _ -> usageError "sat needs either one expression or --dimacs FILE"
  where
    brute = option "solver" args == Just "brute"
    cfg =
      DPLLConfig
        (maybe (cfgHeuristic defaultConfig) id (option "heuristic" args >>= parseHeuristic))
        (not (flag "no-pure" args))
    naive = flag "naive-cnf" args
    solverDesc
      | brute = "brute force"
      | otherwise =
          "DPLL (heuristic: " ++ heuristicName (cfgHeuristic cfg)
            ++ (if cfgPureLiterals cfg then "" else ", no pure literals") ++ ")"

    timed :: a -> (a -> Int) -> IO (a, Double)
    timed x forceIt = do
      t0 <- getMonotonicTimeNSec
      _ <- evaluate (forceIt x)
      t1 <- getMonotonicTimeNSec
      pure (x, fromIntegral (t1 - t0) / 1e6)

    statLines st ms =
      if flag "stats" args
        then
          [ ""
          , "Statistics:"
          ]
            ++ ( if brute
                   then ["  assignments checked: " ++ show (stAssignmentsChecked st)]
                   else
                     [ "  decisions: " ++ show (stDecisions st)
                     , "  propagations: " ++ show (stPropagations st)
                     , "  pure literals: " ++ show (stPureLiterals st)
                     , "  conflicts: " ++ show (stConflicts st)
                     ]
               )
            ++ ["  time: " ++ printf "%.3f" (ms :: Double) ++ " ms"]
        else []

    bruteTooLarge k =
      inputError
        ( "brute force over " ++ show k ++ " variables would try 2^" ++ show k
            ++ " assignments; the limit is " ++ show bruteForceLimit ++ " (use --solver dpll)" )

    satProp p
      | brute && length (variables p) > bruteForceLimit = bruteTooLarge (length (variables p))
      | otherwise = do
        let run =
              if brute
                then bruteForceProp p
                else dpllOnProp cfg naive p
        ((model, st), ms) <- timed run (\(m, s) -> maybe 0 Map.size m + stDecisions s + stAssignmentsChecked s)
        let full env = Map.union env (Map.fromList [(v, False) | v <- variables p])
        ok . unlines $
          [ "Expression: " ++ pretty n p
          , "Solver: " ++ solverDesc ++ (if not brute then if naive then ", distribution CNF" else ", Tseitin CNF" else "")
          , "Result: " ++ maybe "UNSATISFIABLE" (const "SATISFIABLE") model
          ]
            ++ maybe [] (\m -> "Model:" : orNone (assignmentLines (full m))) model
            ++ statLines st ms

    satDimacs path src = case parseDimacs src of
      Left d -> pure (Output "" ("Error in " ++ path ++ ", " ++ renderDiagnostic src d) 1)
      Right cnf
        | brute && cnfNumVars cnf > bruteForceLimit -> bruteTooLarge (cnfNumVars cnf)
        | otherwise -> do
            let r = if brute then bruteForceCNF cnf else dpllWith cfg cnf
            (_, ms) <- timed r (\x -> maybe 0 IntMap.size (srModel x) + stDecisions (srStats x))
            ok . unlines $
              [ "File: " ++ path ++ " (" ++ show (cnfNumVars cnf) ++ " variables, "
                  ++ show (length (cnfClauses cnf)) ++ " clauses)"
              , "Solver: " ++ solverDesc
              , "Result: " ++ maybe "UNSATISFIABLE" (const "SATISFIABLE") (srModel r)
              ]
                ++ maybe [] (\m -> ["Model: " ++ (if IntMap.null m then "(no variables)" else unwords [show (if b then v else negate v) | (v, b) <- IntMap.toList m])]) (srModel r)
                ++ statLines (srStats r) ms

    orNone [] = ["  (no variables)"]
    orNone xs = xs

benchCmd :: String -> Args -> IO Output
benchCmd ex args = case config of
  Left err -> usageError err
  Right cfg -> do
    r <- runExperiment cfg ex
    case r of
      Left err -> usageError (err ++ "; choose " ++ intercalate ", " (map fst experimentNames))
      Right out -> ok out
  where
    d = defaultBenchConfig
    num :: String -> Int -> Either String Int
    num k def = case option k args of
      Nothing -> Right def
      Just v -> case readNat v of
        Just x | x <= 1000000000 -> Right x
        _ -> Left ("--" ++ k ++ " needs a number from 0 to 1000000000")
    config = do
      seed <- case option "seed" args of
        Nothing -> Right (bcSeed d)
        Just v
          | all isDigit v, not (null v), read v <= (fromIntegral (maxBound :: Word64) :: Integer) -> Right (fromInteger (read v))
          | otherwise -> Left "--seed needs a number from 0 to 2^64 - 1"
      inst <- num "instances" (bcInstances d)
      reps <- num "repeats" (bcRepeats d)
      vars <- num "vars" (bcVars d)
      maxV <- num "max-vars" (bcMaxVars d)
      bmax <- num "brute-max-vars" (bcBruteMaxVars d)
      holes <- num "max-holes" (bcMaxHoles d)
      pairs <- num "max-pairs" (bcMaxPairs d)
      solvers <- case option "solvers" args of
        Nothing -> Right (bcSolvers d)
        Just s -> mapM (\x -> maybe (Left ("unknown solver '" ++ x ++ "'")) Right (parseSolver x)) (splitComma s)
      when (ex == "ratio" && vars < 3) $ Left "--vars must be at least 3 for random 3-SAT"
      pure
        d { bcSeed = seed, bcInstances = inst, bcRepeats = reps, bcVars = vars
          , bcMaxVars = maxV, bcBruteMaxVars = min bmax maxBruteForceVars, bcMaxHoles = holes
          , bcMaxPairs = pairs, bcSolvers = solvers }
    splitComma s = case break (== ',') s of
      (a, ',' : b) -> a : splitComma b
      (a, _) -> [a]
