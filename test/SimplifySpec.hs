module SimplifySpec (spec) where

import Generators
import Logic.Prop.Parser
import Logic.Prop.Semantics
import Logic.Prop.Simplify
import Logic.Prop.Syntax
import Test.Hspec
import Test.QuickCheck

p' :: String -> Prop
p' s = either (error . show) id (parseProp s)

simplifiesTo :: String -> String -> Expectation
simplifiesTo x y = simplify (p' x) `shouldBe` p' y

spec :: Spec
spec = do
  describe "examples" $ do
    it "simplifies A & (B | !B) to A" $ "A & (B | !B)" `simplifiesTo` "A"
    it "removes double negation" $ "!!A" `simplifiesTo` "A"
    it "folds constants" $ "(A | F) & T" `simplifiesTo` "A"
    it "applies idempotence and complement" $ do
      "A & A" `simplifiesTo` "A"
      "A & !A" `simplifiesTo` "F"
      "!A | A" `simplifiesTo` "T"
    it "applies absorption" $ do
      "A & (A | B)" `simplifiesTo` "A"
      "(B & A) | A" `simplifiesTo` "A"
    it "simplifies xor, implication and biconditional with constants" $ do
      "A ^ T" `simplifiesTo` "!A"
      "A -> F" `simplifiesTo` "!A"
      "F <-> A" `simplifiesTo` "!A"
      "A -> A" `simplifiesTo` "T"
    it "records the rewrite steps for A & (B | !B)" $
      map stepRule (simplifySteps (p' "A & (B | !B)")) `shouldBe` [Complement, Identity]
    it "keeps formulas without redexes" $ "A & B | C" `simplifiesTo` "A & B | C"

  describe "properties (docs/proofs/03-simplification.md)" $ do
    it "is sound: the result is equivalent to the input" $
      forAllProp $ \p -> equivalent (simplify p) p
    it "every rule application is sound" $
      forAllProp $ \p -> conjoin [equivalent (stepRedex s) (stepContractum s) | s <- simplifySteps p]
    it "every step strictly decreases the size" $
      forAllProp $ \p ->
        let sizes = map size (p : map stepResult (simplifySteps p))
         in and (zipWith (>) sizes (drop 1 sizes))
    it "terminates within |φ| steps" $
      forAllProp $ \p -> length (simplifySteps p) < size p
    it "reaches a normal form" $
      forAllProp $ \p -> isSimplified (simplify p)
    it "the one-pass simplifier equals the step-by-step result" $
      forAllProp $ \p -> simplify p === foldl (\_ s -> stepResult s) p (simplifySteps p)
    it "is idempotent" $
      forAllProp $ \p -> simplify (simplify p) === simplify p
    it "never introduces variables" $
      forAllProp $ \p -> all (`elem` variables p) (variables (simplify p))
