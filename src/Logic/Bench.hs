{-# OPTIONS_GHC -fno-full-laziness #-}

-- | Reproducible solver experiments with CSV output.
--
-- Instances are generated from a seed with "Logic.Random", so every run
-- with the same options solves exactly the same problems; only the
-- wall-clock columns vary between machines and runs. Each solver sees the
-- same instances.
module Logic.Bench
  ( Solver (..)
  , solverLabel
  , parseSolver
  , BenchConfig (..)
  , defaultBenchConfig
  , experimentNames
  , runExperiment
  , solve
  ) where

import Control.Exception (evaluate)
import qualified Data.IntMap.Strict as IntMap
import Data.List (intercalate, sort)
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import Logic.Prop.NormalForm (clausesOf)
import Logic.Prop.Tseitin
import Logic.Random
import Logic.SAT.BruteForce
import Logic.SAT.CNF
import Logic.SAT.DPLL
import Logic.SAT.Generate
import Text.Printf (printf)

data Solver
  = Brute
  | DPLLSolver DPLLConfig
  deriving stock (Eq, Show)

solverLabel :: Solver -> String
solverLabel Brute = "brute"
solverLabel (DPLLSolver (DPLLConfig h pureLits)) =
  "dpll-" ++ heuristicName h ++ (if pureLits then "" else "-nopure")

-- | @brute@, @dpll@ (default configuration), @dpll-<heuristic>@ or
-- @dpll-<heuristic>-nopure@.
parseSolver :: String -> Maybe Solver
parseSolver s = case s of
  "brute" -> Just Brute
  "dpll" -> Just (DPLLSolver defaultConfig)
  _ -> lookup s [(solverLabel x, x) | x <- allSolvers]
  where
    allSolvers =
      Brute : [DPLLSolver (DPLLConfig h p) | h <- [minBound .. maxBound], p <- [True, False]]

solve :: Solver -> CNF -> SolveResult
solve Brute = bruteForceCNF
solve (DPLLSolver cfg) = dpllWith cfg

data BenchConfig = BenchConfig
  { bcSeed :: Word64
  , bcInstances :: Int
  -- ^ Random instances per data point.
  , bcRepeats :: Int
  -- ^ Timing repetitions for deterministic instances (pigeonhole).
  , bcVars :: Int
  -- ^ Number of variables for the ratio sweep.
  , bcMaxVars :: Int
  -- ^ Largest number of variables for the scaling experiment.
  , bcBruteMaxVars :: Int
  -- ^ Brute force is skipped above this many variables.
  , bcMaxHoles :: Int
  , bcMaxPairs :: Int
  , bcSolvers :: [Solver]
  }
  deriving stock (Eq, Show)

defaultBenchConfig :: BenchConfig
defaultBenchConfig =
  BenchConfig
    { bcSeed = 2026
    , bcInstances = 20
    , bcRepeats = 3
    , bcVars = 16
    , bcMaxVars = 60
    , bcBruteMaxVars = 20
    , bcMaxHoles = 7
    , bcMaxPairs = 12
    , bcSolvers =
        Brute : [DPLLSolver (DPLLConfig h True) | h <- [minBound .. maxBound]]
    }

experimentNames :: [(String, String)]
experimentNames =
  [ ("ratio", "random 3-SAT, fixed variables, clause/variable ratio 1.0 to 8.0")
  , ("scaling", "random 3-SAT at ratio 4.26, growing number of variables")
  , ("pigeonhole", "PHP(h+1, h), unsatisfiable, growing number of holes")
  , ("cnf-size", "distribution CNF versus Tseitin CNF on (a1 ∧ b1) ∨ … ∨ (ak ∧ bk)")
  ]

-- | Run an experiment and return CSV text.
runExperiment :: BenchConfig -> String -> IO (Either String String)
runExperiment cfg name = case name of
  "ratio" -> Right <$> ratioSweep cfg
  "scaling" -> Right <$> scaling cfg
  "pigeonhole" -> Right <$> pigeon cfg
  "cnf-size" -> pure (Right (cnfSize cfg))
  _ -> pure (Left ("unknown experiment '" ++ name ++ "'"))

-- Timing -------------------------------------------------------------------

-- | Force a result completely and return the elapsed time in milliseconds.
timeSolve :: Solver -> CNF -> IO (Double, SolveResult)
timeSolve s cnf = do
  _ <- evaluate (sum (map length (cnfClauses cnf)))
  t0 <- getMonotonicTimeNSec
  let r = solve s cnf
  _ <- evaluate (force r)
  t1 <- getMonotonicTimeNSec
  pure (fromIntegral (t1 - t0) / 1e6, r)
  where
    force (SolveResult m st) =
      maybe 0 IntMap.size m + stDecisions st + stPropagations st + stConflicts st
        + stPureLiterals st + stAssignmentsChecked st

median :: [Double] -> Double
median [] = 0
median xs =
  let s = sort xs
      k = length s
   in if odd k then s !! (k `div` 2) else (s !! (k `div` 2 - 1) + s !! (k `div` 2)) / 2

mean :: [Double] -> Double
mean [] = 0
mean xs = sum xs / fromIntegral (length xs)

fmt :: Double -> String
fmt = printf "%.3f"

csv :: [String] -> [[String]] -> String
csv header rows = unlines (map (intercalate ",") (header : rows))

-- | Generate @count@ random 3-SAT instances from a seed.
instances :: Word64 -> Int -> Int -> Int -> [CNF]
instances seed count n m = go count (mkGen seed)
  where
    go 0 _ = []
    go i g = let (c, g') = randomKSat 3 n m g in c : go (i - 1 :: Int) g'

-- | Statistics of one solver over a batch of instances.
batchRow :: Solver -> [CNF] -> IO [String]
batchRow s cnfs = do
  results <- mapM (timeSolve s) cnfs
  let times = map fst results
      rs = map snd results
      satFrac = fromIntegral (length [() | r <- rs, Just _ <- [srModel r]]) / fromIntegral (max 1 (length rs))
      med f = median (map (fromIntegral . f . srStats) rs)
  pure
    [ solverLabel s
    , show (length rs)
    , fmt satFrac
    , fmt (median times)
    , fmt (mean times)
    , fmt (med stDecisions)
    , fmt (med stConflicts)
    , fmt (med stAssignmentsChecked)
    ]

batchHeader :: [String]
batchHeader =
  [ "solver", "instances", "sat_fraction", "median_ms", "mean_ms"
  , "median_decisions", "median_conflicts", "median_assignments_checked" ]

usable :: BenchConfig -> Int -> Solver -> Bool
usable cfg n s = case s of
  Brute -> n <= bcBruteMaxVars cfg
  _ -> True

-- Experiments ----------------------------------------------------------------

ratioSweep :: BenchConfig -> IO String
ratioSweep cfg = do
  let n = bcVars cfg
      ratios = [1.0, 1.5 .. 8.0] :: [Double]
  rows <- fmap concat . mapM (point n) $ zip [0 :: Word64 ..] ratios
  pure (csv (["vars", "clauses", "ratio"] ++ batchHeader) rows)
  where
    point n (i, r) = do
      let m = round (r * fromIntegral n)
          cnfs = instances (bcSeed cfg + i) (bcInstances cfg) n m
      mapM
        (\s -> ([show n, show m, fmt r] ++) <$> batchRow s cnfs)
        (filter (usable cfg n) (bcSolvers cfg))

scaling :: BenchConfig -> IO String
scaling cfg = do
  let sizes = takeWhile (<= bcMaxVars cfg) [5, 10 ..]
  rows <- fmap concat . mapM point $ zip [0 :: Word64 ..] sizes
  pure (csv (["vars", "clauses"] ++ batchHeader) rows)
  where
    point (i, n) = do
      let m = round (4.26 * fromIntegral n :: Double)
          cnfs = instances (bcSeed cfg + 1000 + i) (bcInstances cfg) n m
      mapM
        (\s -> ([show n, show m] ++) <$> batchRow s cnfs)
        (filter (usable cfg n) (bcSolvers cfg))

pigeon :: BenchConfig -> IO String
pigeon cfg = do
  rows <- fmap concat . mapM point $ [1 .. bcMaxHoles cfg]
  pure
    ( csv
        [ "holes", "pigeons", "vars", "clauses", "solver", "result", "median_ms"
        , "decisions", "conflicts", "assignments_checked" ]
        rows
    )
  where
    point h = do
      let cnf = pigeonhole (h + 1) h
          n = cnfNumVars cnf
      mapM
        ( \s -> do
            runs <- mapM (const (timeSolve s cnf)) [1 .. max 1 (bcRepeats cfg)]
            let r = case runs of
                  ((_, x) : _) -> x
                  [] -> error "pigeon: no runs"
                st = srStats r
            pure
              [ show h, show (h + 1), show n, show (length (cnfClauses cnf)), solverLabel s
              , maybe "UNSAT" (const "SAT") (srModel r)
              , fmt (median (map fst runs))
              , show (stDecisions st), show (stConflicts st), show (stAssignmentsChecked st)
              ]
        )
        (filter (usable cfg n) (bcSolvers cfg))

cnfSize :: BenchConfig -> String
cnfSize cfg =
  csv
    [ "pairs", "original_vars", "distribution_clauses", "distribution_literals"
    , "tseitin_vars", "tseitin_clauses", "tseitin_literals" ]
    [ [ show k, show (2 * k)
      , show (length naive), show (sum (map length naive))
      , show (2 * k + length (tsFreshVars ts)), show (length (tsClauses ts))
      , show (sum (map length (tsClauses ts)))
      ]
    | k <- [1 .. bcMaxPairs cfg]
    , let p = pairDisjunction k
          naive = clausesOf p
          ts = tseitin p
    ]
