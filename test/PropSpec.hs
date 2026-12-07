module PropSpec (spec) where

import qualified Data.Map.Strict as Map
import Generators
import Logic.Prop.Eval
import Logic.Prop.Parser
import Logic.Prop.Semantics
import Logic.Prop.Syntax
import Logic.Prop.TruthTable
import Test.Hspec
import Test.QuickCheck

p' :: String -> Prop
p' s = either (error . show) id (parseProp s)

spec :: Spec
spec = do
  describe "variables" $ do
    it "are sorted and unique" $
      variables (p' "C & A | B & A") `shouldBe` ["A", "B", "C"]
    it "are empty for a closed formula" $
      variables (p' "T & !F") `shouldBe` []

  describe "evaluation" $ do
    it "follows the truth tables of all connectives" $ do
      let env x y = Map.fromList [("A", x), ("B", y)]
          row f = [evalTotal (env x y) (p' f) | x <- [False, True], y <- [False, True]]
      row "A & B" `shouldBe` [False, False, False, True]
      row "A | B" `shouldBe` [False, True, True, True]
      row "A ^ B" `shouldBe` [False, True, True, False]
      row "A -> B" `shouldBe` [True, True, False, True]
      row "A <-> B" `shouldBe` [True, False, False, True]
      row "!A" `shouldBe` [True, True, False, False]
    it "reports unassigned variables" $
      eval (Map.fromList [("A", True)]) (p' "A & B") `shouldBe` Left ["B"]

  describe "truth tables" $ do
    it "have 2^n rows in binary counting order" $
      forAllProp $ \p ->
        let tt = truthTable p
            n = length (variables p)
         in length (ttRows tt) === 2 ^ n
              .&&. map fst (ttRows tt) === sequence (replicate n [False, True])
    it "agree with evaluation" $
      forAllProp $ \p ->
        let tt = truthTable p
         in conjoin [evalTotal (Map.fromList (zip (ttVars tt) vs)) p === r | (vs, r) <- ttRows tt]

  describe "tautologies and contradictions" $ do
    it "recognises classical tautologies" $
      mapM_
        (\f -> isTautology (p' f) `shouldBe` True)
        [ "A | !A"
        , "((A -> B) -> A) -> A"
        , "(A -> B) <-> (!B -> !A)"
        , "!(A & B) <-> (!A | !B)"
        , "A ^ B <-> !(A <-> B)"
        ]
    it "recognises contradictions" $
      mapM_ (\f -> isContradiction (p' f) `shouldBe` True) ["A & !A", "(A <-> B) & (A ^ B)", "F"]
    it "detects that A & (B | !B) is neither" $ do
      isTautology (p' "A & (B | !B)") `shouldBe` False
      isContradiction (p' "A & (B | !B)") `shouldBe` False
    it "duality: φ is a tautology iff ¬φ is a contradiction" $
      forAllProp $ \p -> isTautology p === isContradiction (Not p)
    it "first model is a model and comes first" $
      forAllProp $ \p -> case firstModel p of
        Nothing -> property (null (models p))
        Just m -> evalTotal m p .&&. Just m === (case models p of (x : _) -> Just x; [] -> Nothing)

  describe "equivalence" $ do
    it "accepts known laws" $
      mapM_
        (\(x, y) -> equivalent (p' x) (p' y) `shouldBe` True)
        [ ("A -> B", "!A | B")
        , ("!(A | B)", "!A & !B")
        , ("A & (B | C)", "(A & B) | (A & C)")
        , ("A <-> B", "(A -> B) & (B -> A)")
        ]
    it "rejects the converse of an implication with a counterexample" $
      equivalence (p' "A -> B") (p' "B -> A")
        `shouldBe` Differ (Map.fromList [("A", False), ("B", True)]) True False
    it "is reflexive" $
      forAllProp $ \p -> equivalent p p
    it "returns counterexamples that really distinguish the formulas" $
      forAllShrink (resize 10 genProp) shrinkProp $ \p ->
        forAllShrink (resize 10 genProp) shrinkProp $ \q ->
          case equivalence p q of
            Equivalent -> property True
            Differ env x y -> evalTotal env p === x .&&. evalTotal env q === y .&&. x =/= y
