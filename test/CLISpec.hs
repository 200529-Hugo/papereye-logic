module CLISpec (spec) where

import Data.List (isInfixOf)
import Logic.CLI
import Test.Hspec

run :: [String] -> IO Output
run = runCli

stdoutOf :: [String] -> IO String
stdoutOf args = outStdout <$> run args

-- | Drop the timing columns (median_ms, mean_ms) from CSV rows.
withoutTimes :: String -> [[String]]
withoutTimes = map (dropCols . splitOn ',') . lines
  where
    dropCols cols = [c | (i, c) <- zip [0 :: Int ..] cols, i `notElem` timeCols]
    timeCols = [6, 7] -- ratio experiment: vars,clauses,ratio,solver,instances,sat_fraction,median_ms,mean_ms
    splitOn d s = case break (== d) s of
      (a, _ : rest) -> a : splitOn d rest
      (a, []) -> [a]

spec :: Spec
spec = do
  describe "analyze" $
    it "prints the full summary shown in the README" $
      stdoutOf ["analyze", "A & (B | !B)"]
        `shouldReturn` unlines
          [ "Expression: A ∧ (B ∨ ¬B)"
          , "Variables: A, B"
          , "Simplified: A"
          , ""
          , "Satisfiable: Yes"
          , "Tautology: No"
          , "Contradiction: No"
          , ""
          , "Satisfying assignment:"
          , "  A = True"
          , "  B = False"
          , ""
          , "Falsifying assignment:"
          , "  A = False"
          , "  B = False"
          ]

  describe "errors" $ do
    it "exits with 1 and shows the position of a syntax error" $ do
      o <- run ["analyze", "A & (B |"]
      outCode o `shouldBe` 1
      outStderr o `shouldBe` unlines ["Error: line 1, column 9: unexpected end of input, expected a formula", "  A & (B |", "          ^"]
    it "exits with 2 on an unknown command" $
      outCode <$> run ["frobnicate"] `shouldReturn` 2
    it "exits with 2 on an unknown option" $
      outCode <$> run ["analyze", "--fast", "A"] `shouldReturn` 2

  describe "table" $
    it "prints all rows" $
      stdoutOf ["table", "A -> B", "--ascii"]
        `shouldReturn` unlines
          [ "A | B | A -> B"
          , "--+---+-------"
          , "0 | 0 | 1"
          , "0 | 1 | 1"
          , "1 | 0 | 0"
          , "1 | 1 | 1"
          , ""
          , "True in 3 of 4 rows."
          ]

  describe "equiv" $ do
    it "confirms an equivalence" $
      stdoutOf ["equiv", "A -> B", "!A | B"] >>= (`shouldContain` "Equivalent: Yes")
    it "gives a counterexample" $
      stdoutOf ["equiv", "A -> B", "B -> A"]
        >>= (`shouldContain` unlines ["Counterexample:", "  A = False", "  B = True", "  left is True, right is False"])

  describe "transformations" $ do
    it "simplify --steps lists every rewrite" $
      stdoutOf ["simplify", "--steps", "A & (B | !B)"]
        `shouldReturn` unlines
          [ "Expression: A ∧ (B ∨ ¬B)"
          , "  1. complement: B ∨ ¬B becomes ⊤"
          , "     A ∧ ⊤"
          , "  2. identity: A ∧ ⊤ becomes A"
          , "     A"
          , "Simplified: A"
          ]
    it "cnf distributes" $
      stdoutOf ["cnf", "A | (B & C)"] >>= (`shouldContain` "CNF: (A ∨ B) ∧ (A ∨ C)")
    it "cnf --dimacs writes DIMACS" $
      stdoutOf ["cnf", "A -> B", "--dimacs"]
        `shouldReturn` unlines ["c PaperEye Logic: A -> B", "c 1 = A", "c 2 = B", "p cnf 2 1", "-1 2 0"]

  describe "sat" $ do
    it "finds a model with DPLL" $
      stdoutOf ["sat", "(A | B) & !A"] >>= (`shouldContain` "Result: SATISFIABLE\nModel:\n  A = False\n  B = True")
    it "reports unsatisfiability with brute force" $
      stdoutOf ["sat", "--solver", "brute", "A & !A"] >>= (`shouldContain` "Result: UNSATISFIABLE")
    it "reads DIMACS files" $
      stdoutOf ["sat", "--dimacs", "examples/unsat.cnf"] >>= (`shouldContain` "Result: UNSATISFIABLE")

  describe "evaluate" $ do
    it "evaluates examples/even-odd.logic as shown in the README" $
      stdoutOf ["evaluate", "examples/even-odd.logic"]
        `shouldReturn` unlines ["Domain size: 5", "Formula: ∀x. Even(x) → ¬Odd(x)", "Result: True"]
    it "evaluates an inline formula with a bounded quantifier" $
      stdoutOf ["evaluate", "forall x in {1..5}. x + 1 > x"]
        `shouldReturn` unlines ["Formula: ∀x ∈ {1..5}. x + 1 > x", "Result: True"]
    it "reports a counterexample" $
      stdoutOf ["evaluate", "forall x in {1..5}. x * x < 10"] >>= (`shouldContain` "Counterexample: x = 4")
    it "evaluates a propositional formula under an assignment" $
      stdoutOf ["evaluate", "A & B", "A=1", "B=0"]
        `shouldReturn` unlines ["Expression: A ∧ B", "Assignment: A = True, B = False", "Result: False"]
    it "evaluates every formula of a larger model" $ do
      out <- stdoutOf ["evaluate", "examples/relations.logic"]
      length (filter ("Result:" `isInfixOf`) (lines out)) `shouldBe` 4
      out `shouldContain` "Counterexample: x = 4"
      out `shouldContain` "Witness: p = 2"

  describe "regressions" $ do
    it "rejects --vars below 3 for random 3-SAT instead of hanging" $
      outCode <$> run ["bench", "ratio", "--vars", "2", "--instances", "1"] `shouldReturn` 2
    it "rejects out-of-range numeric options" $
      outCode <$> run ["bench", "ratio", "--instances", "18446744073709551615"] `shouldReturn` 2
    it "rejects a negative --max-vars" $
      outCode <$> run ["table", "A", "--max-vars", "-1"] `shouldReturn` 2
    it "limits brute force on formulas" $ do
      let big = foldr1 (\a b -> a ++ " & " ++ b) ["x" ++ show i | i <- [1 .. 31 :: Int]]
      o <- run ["sat", "--solver", "brute", big]
      outCode o `shouldBe` 1
      outStderr o `shouldContain` "use --solver dpll"
    it "rejects DIMACS numbers that do not fit" $ do
      -- dist-newstyle always exists when the suite runs through cabal
      writeFile "dist-newstyle/huge.cnf" "p cnf 2 1\n18446744073709551617 0\n"
      outCode <$> run ["sat", "--dimacs", "dist-newstyle/huge.cnf"] `shouldReturn` 1
    it "treats a valid expression as an expression even if a file has that name" $ do
      o <- run ["evaluate", "examples"]
      outStderr o `shouldContain` "no value for examples"
    it "rejects assignments to variables that do not occur" $
      outCode <$> run ["evaluate", "A & B", "A=1", "B=0", "C=1"] `shouldReturn` 2
    it "rejects duplicate assignments" $
      outCode <$> run ["evaluate", "A", "A=1", "A=0"] `shouldReturn` 2
    it "rejects assignments for predicate formulas" $
      outCode <$> run ["evaluate", "x > 1", "x=1"] `shouldReturn` 2

  describe "bench" $ do
    it "is reproducible apart from timings" $ do
      a <- stdoutOf ["bench", "ratio", "--vars", "8", "--instances", "3", "--seed", "5"]
      b <- stdoutOf ["bench", "ratio", "--vars", "8", "--instances", "3", "--seed", "5"]
      withoutTimes a `shouldBe` withoutTimes b
    it "produces the exact CNF size table" $
      stdoutOf ["bench", "cnf-size", "--max-pairs", "3"]
        `shouldReturn` unlines
          [ "pairs,original_vars,distribution_clauses,distribution_literals,tseitin_vars,tseitin_clauses,tseitin_literals"
          , "1,2,2,2,3,4,8"
          , "2,4,4,8,7,10,22"
          , "3,6,8,24,11,16,36"
          ]
