module PredSpec (spec) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Generators
import Logic.Lexer
import Logic.Pred.Eval
import Logic.Pred.Model
import Logic.Pred.Parser
import Logic.Pred.Syntax
import Test.Hspec
import Test.QuickCheck

evenOddModel :: String
evenOddModel =
  unlines
    [ "domain = {1, 2, 3, 4, 5}"
    , ""
    , "predicate Even = {2, 4}"
    , "predicate Odd = {1, 3, 5}"
    , ""
    , "formula = forall x. Even(x) -> !Odd(x)"
    ]

model :: String -> Model
model s = either (error . show) id (parseModel s)

formula :: String -> Formula
formula s = either (error . show) id (parseFormula s)

-- | The model used by the property tests: P = {0, 2, 4}, R = {(x, y) | x < y}.
testModel :: Model
testModel =
  emptyModel
    { modelPredicates =
        Map.fromList
          [ ("P", Extensional (Just 1) (Set.fromList [[0], [2], [4]]))
          , ("R", Defined ["a", "b"] (FCmp CLt (TVar "a") (TVar "b")))
          ]
    }

closedValue :: Formula -> Bool
closedValue = evalFormula testModel Map.empty

errorLine :: String -> Maybe Int
errorLine s = either (Just . posLine . diagPos) (const Nothing) (parseModel s)

errorText :: String -> String
errorText s = either diagMessage (const "") (parseModel s)

spec :: Spec
spec = do
  describe "examples/even-odd.logic" $ do
    it "parses domain, predicates and formula" $ do
      let m = model evenOddModel
      modelDomain m `shouldBe` Just [1 .. 5]
      Map.keys (modelPredicates m) `shouldBe` ["Even", "Odd"]
      length (modelFormulas m) `shouldBe` 1
    it "evaluates to true" $
      map (exValue . explain (model evenOddModel) . snd) (modelFormulas (model evenOddModel)) `shouldBe` [True]

  describe "evaluation" $ do
    it "decides a bounded quantifier over arithmetic" $
      exValue (explain emptyModel (formula "forall x in {1,2,3,4,5}: x + 1 > x")) `shouldBe` True
    it "gives the first counterexample of a false ∀" $
      explain emptyModel (formula "forall x in {1..5}. x * x < 10")
        `shouldBe` Explanation False [(Forall, "x", 4)]
    it "gives the first witness of a true ∃" $
      explain emptyModel (formula "exists x in {-3..3}. x * x = 4")
        `shouldBe` Explanation True [(Exists, "x", -2)]
    it "follows nested quantifiers for explanations" $
      explain emptyModel (formula "forall x in {1..3}. forall y in {1..3}. x + y < 6")
        `shouldBe` Explanation False [(Forall, "x", 3), (Forall, "y", 3)]
    it "treats empty domains correctly" $ do
      closedValue (formula "forall x in {}. false") `shouldBe` True
      closedValue (formula "exists x in {}. true") `shouldBe` False
    it "lets arithmetic leave the domain" $
      closedValue (formula "forall x in {5}. x + 1 = 6") `shouldBe` True
    it "makes extensional predicates false outside their tuples" $
      closedValue (formula "P(1) | P(6)") `shouldBe` False
    it "evaluates defined predicates with their parameters" $
      closedValue (formula "R(1, 2) & !R(2, 1)") `shouldBe` True
    it "inner bindings shadow outer ones" $
      closedValue (formula "forall x in {1}. exists x in {7}. x = 7") `shouldBe` True

  describe "properties (docs/proofs/06-predicate-evaluation.md)" $ do
    it "∀ is the conjunction of its instances" $
      forAll genDomain $ \d -> forAll (resize 6 (genFormula ["x"])) $ \body ->
        closedValue (FQuant Forall "x" (Just d) body)
          === all (\v -> closedValue (substitute "x" v body)) d
    it "∃ is the disjunction of its instances" $
      forAll genDomain $ \d -> forAll (resize 6 (genFormula ["x"])) $ \body ->
        closedValue (FQuant Exists "x" (Just d) body)
          === any (\v -> closedValue (substitute "x" v body)) d
    it "¬∀x.φ ≡ ∃x.¬φ" $
      forAll genDomain $ \d -> forAll (resize 6 (genFormula ["x"])) $ \body ->
        closedValue (FNot (FQuant Forall "x" (Just d) body))
          === closedValue (FQuant Exists "x" (Just d) (FNot body))
    it "explanations are correct: each binding keeps the formula's value" $
      forAll genClosedFormula $ \f ->
        let Explanation v bs = explain testModel f
            check _ [] = True
            check (FQuant q x _ body) ((q', x', val) : rest) =
              q == q' && x == x' && closedValue (substitute x val body) == v
                && check (substitute x val body) rest
            check _ _ = False
         in v === closedValue f .&&. property (check f bs)
    it "generated closed formulas validate" $
      forAll genClosedFormula $ \f -> validateClosedFormula testModel f === Right ()

  describe "model files" $ do
    it "accepts binary relations, ranges and defined predicates" $ do
      let m =
            model $
              unlines
                [ "domain = {0..3}"
                , "predicate Lt = {(0, 1), (1, 2)}"
                , "predicate Small = {0..1}"
                , "predicate Gt(x, y) = x > y"
                , "formula = forall x y. Lt(x, y) -> Gt(y, x)"
                , "formula = exists x. Small(x) & x > 0"
                ]
      map (exValue . explain m . snd) (modelFormulas m) `shouldBe` [True, True]
    it "reports an unknown predicate with its line" $ do
      let src = unlines ["domain = {1}", "", "formula = forall x. Evn(x)"]
      errorLine src `shouldBe` Just 3
      errorText src `shouldBe` "predicate 'Evn' is not defined"
    it "reports an arity mismatch" $
      errorText (unlines ["domain = {1}", "predicate E = {1}", "formula = forall x. E(x, x)"])
        `shouldBe` "predicate 'E' expects 1 argument but is given 2"
    it "reports an unbound variable" $
      errorText (unlines ["domain = {1}", "formula = x > 0"]) `shouldBe` "unbound variable: x"
    it "reports a quantifier without a domain" $
      errorText "formula = forall x. x = x" `shouldContain` "has no domain"
    it "reports a second domain" $
      errorLine (unlines ["domain = {1}", "domain = {2}", "formula = true"]) `shouldBe` Just 2
    it "reports duplicate predicates" $
      errorLine (unlines ["predicate P = {1}", "predicate P = {2}", "formula = true"]) `shouldBe` Just 2
    it "reports mixed tuple lengths" $
      errorText (unlines ["predicate P = {1, (1, 2)}", "formula = true"]) `shouldContain` "different lengths"
    it "reports recursive definitions" $
      errorText (unlines ["predicate A(x) = B(x)", "predicate B(x) = A(x)", "formula = A(1)"])
        `shouldContain` "recursive"
    it "names only the cycle, not the path leading to it" $
      errorText (unlines ["predicate A(x) = B(x)", "predicate B(x) = C(x)", "predicate C(x) = B(x)", "formula = A(1)"])
        `shouldBe` "predicate definitions are recursive: B → C → B"
    it "checks a deep acyclic predicate hierarchy in near-linear time" $ do
      -- Fibonacci-shaped dependency DAG: exponential for a DFS without memo.
      let defs =
            ["predicate P0(x) = x = 1", "predicate P1(x) = x = 1"]
              ++ ["predicate P" ++ show i ++ "(x) = P" ++ show (i - 1) ++ "(x) & P" ++ show (i - 2) ++ "(x)" | i <- [2 .. 60 :: Int]]
      errorLine (unlines (["domain = {1}"] ++ defs ++ ["formula = true"])) `shouldBe` Nothing
    it "rejects predicate applications without arguments" $
      parseFormula "P()" `shouldSatisfy` either (const True) (const False)
    it "requires a formula" $
      errorText "domain = {1}" `shouldContain` "no 'formula'"
    it "reports syntax errors with line and column" $
      either (\d -> (posLine (diagPos d), posCol (diagPos d))) (const (0, 0)) (parseModel "domain = {1}\nformula = forall x. P(x) &\n")
        `shouldBe` (3, 1)
