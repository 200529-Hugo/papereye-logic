module NormalFormSpec (spec) where

import qualified Data.Map.Strict as Map
import Generators
import Logic.Prop.Eval
import Logic.Prop.NormalForm
import Logic.Prop.Parser
import Logic.Prop.Semantics
import Logic.Prop.Syntax
import Logic.Prop.Tseitin
import Logic.SAT.BruteForce
import Logic.SAT.CNF
import Logic.SAT.Generate
import Test.Hspec
import Test.QuickCheck

p' :: String -> Prop
p' s = either (error . show) id (parseProp s)

spec :: Spec
spec = do
  describe "NNF" $ do
    it "pushes negations inward" $
      toNNF (p' "!(A & !B)") `shouldBe` p' "!A | B"
    it "removes implications" $
      toNNF (p' "A -> B") `shouldBe` p' "!A | B"
    it "has NNF shape" $ forAllProp (isNNF . toNNF)
    it "is equivalent to the input" $ forAllProp $ \p -> equivalent (toNNF p) p

  describe "CNF by distribution" $ do
    it "distributes ∨ over ∧" $
      toCNF (p' "A | (B & C)") `shouldBe` p' "(A | B) & (A | C)"
    it "drops tautological clauses, so a tautological clause becomes ⊤" $ do
      toCNF (p' "A | !A") `shouldBe` Const True
      toCNF (p' "(A | !A) & B") `shouldBe` p' "B"
    it "does not detect contradictions spread over several clauses" $
      toCNF (p' "A & !A") `shouldBe` p' "!A & A"
    it "has CNF shape" $ forAllProp (isCNF . toCNF)
    it "is equivalent to the input" $ forAllProp $ \p -> equivalent (toCNF p) p
    it "grows exponentially on the pair family" $
      map (length . clausesOf . pairDisjunction) [1 .. 6] `shouldBe` map (2 ^) [1 .. 6 :: Int]

  describe "DNF by distribution" $ do
    it "distributes ∧ over ∨" $
      toDNF (p' "A & (B | C)") `shouldBe` p' "(A & B) | (A & C)"
    it "has DNF shape" $ forAllProp (isDNF . toDNF)
    it "is equivalent to the input" $ forAllProp $ \p -> equivalent (toDNF p) p
    it "lists exactly the models when every cube is complete" $
      length (cubesOf (p' "A ^ B")) `shouldBe` 2
    it "drops contradictory cubes, so a contradiction becomes ⊥" $
      toDNF (p' "A & !A") `shouldBe` Const False

  describe "Tseitin (docs/proofs/04-tseitin.md)" $ do
    -- Brute force over the Tseitin CNF enumerates 2^(variables + gates)
    -- assignments, so these properties use small formulas.
    let forAllSmall = forAllShrink (resize 5 genProp) shrinkProp
    it "is equisatisfiable with the input" $
      forAllSmall $ \p ->
        let t = tseitin p
            (cnf, _) = encodeClauses (variables p) (tsClauses t)
         in (srModel (bruteForceCNF cnf) /= Nothing) === isSatisfiable p
    it "has models that restrict to models of the input" $
      forAllSmall $ \p ->
        let t = tseitin p
            vs = variables p
            (cnf, enc) = encodeClauses vs (tsClauses t)
         in case srModel (bruteForceCNF cnf) of
              Nothing -> property True
              Just m -> property (evalTotal (decodeModel enc vs m) p)
    it "extends every model of the input to a model of the output" $
      forAllSmall $ \p ->
        let t = tseitin p
            vs = variables p
            (cnf, enc) = encodeClauses vs (tsClauses t)
            fixed env = CNF (cnfNumVars cnf) (cnfClauses cnf ++ [[if b then i else negate i] | (v, b) <- Map.toList env, let i = encIndex enc Map.! v])
         in conjoin [srModel (bruteForceCNF (fixed env)) =/= Nothing | env <- take 8 (models p)]
    it "is linear: at most 4 clauses per connective plus one" $
      forAllProp $ \p -> length (tsClauses (tseitin p)) <= 4 * size p + 1
    it "avoids the formula's own variable names" $
      tsFreshVars (tseitin (p' "τ1 & τ2 | A")) `shouldBe` ["τ3", "τ4"]
    it "stays linear on the pair family" $
      map (length . tsClauses . tseitin . pairDisjunction) [1, 2, 4, 8] `shouldBe` [4, 10, 22, 46]
