module LexerParserSpec (spec) where

import Generators
import Logic.Lexer
import Logic.Pred.Parser
import Logic.Pred.Pretty
import Logic.Pred.Syntax
import Logic.Prop.Parser
import Logic.Prop.Pretty
import Logic.Prop.Syntax
import Test.Hspec
import Test.QuickCheck

col :: Either Diagnostic a -> Maybe Int
col (Left d) = Just (posCol (diagPos d))
col (Right _) = Nothing

msg :: Either Diagnostic a -> String
msg (Left d) = diagMessage d
msg (Right _) = ""

a, b, c :: Prop
a = Var "A"
b = Var "B"
c = Var "C"

spec :: Spec
spec = do
  describe "lexer" $ do
    it "reads ASCII and Unicode spellings as the same tokens" $
      map locTok <$> tokenize "! & | ^ -> <->"
        `shouldBe` map locTok <$> tokenize "¬ ∧ ∨ ⊕ → ↔"
    it "uses maximal munch for <-> and <=" $
      map locTok <$> tokenize "<-> <= <"
        `shouldBe` Right [TIff, TLe, TLt, TEOF]
    it "tracks lines and columns" $
      map locPos <$> tokenize "A\n  B"
        `shouldBe` Right [Pos 1 1, Pos 2 3, Pos 2 4]
    it "skips comments" $
      map locTok <$> tokenize "A # comment\nB"
        `shouldBe` Right [TIdent "A", TIdent "B", TEOF]
    it "rejects unknown characters with their position" $
      col (tokenize "A $ B") `shouldBe` Just 3

  describe "propositional parser" $ do
    it "parses A & (B | !B)" $
      parseProp "A & (B | !B)" `shouldBe` Right (And a (Or b (Not b)))
    it "gives ¬ the highest precedence" $
      parseProp "!A & B" `shouldBe` Right (And (Not a) b)
    it "binds ∧ tighter than ⊕ tighter than ∨" $
      parseProp "A | B ^ C & A" `shouldBe` Right (Or a (Xor b (And c a)))
    it "makes ∧ and ∨ left-associative" $ do
      parseProp "A & B & C" `shouldBe` Right (And (And a b) c)
      parseProp "A | B | C" `shouldBe` Right (Or (Or a b) c)
    it "makes → and ↔ right-associative" $ do
      parseProp "A -> B -> C" `shouldBe` Right (Implies a (Implies b c))
      parseProp "A <-> B <-> C" `shouldBe` Right (Iff a (Iff b c))
    it "binds → tighter than ↔" $
      parseProp "A -> B <-> C" `shouldBe` Right (Iff (Implies a b) c)
    it "reads constants" $
      parseProp "T | false | 1 | ⊥" `shouldBe` Right (Or (Or (Or (Const True) (Const False)) (Const True)) (Const False))
    it "reports a missing operand at the end of the input" $ do
      col (parseProp "A & (B |") `shouldBe` Just 9
      msg (parseProp "A & (B |") `shouldBe` "unexpected end of input, expected a formula"
    it "reports a doubled operator" $
      col (parseProp "A & & B") `shouldBe` Just 5
    it "reports a missing closing parenthesis" $
      msg (parseProp "(A & B") `shouldContain` "expected"
    it "rejects trailing input" $
      col (parseProp "A B") `shouldBe` Just 3
    it "round-trips through the Unicode printer" $
      forAllProp $ \p -> parseProp (pretty Unicode p) === Right p
    it "round-trips through the ASCII printer" $
      forAllProp $ \p -> parseProp (pretty Ascii p) === Right p

  describe "predicate parser" $ do
    it "parses a bounded quantifier with arithmetic" $
      parseFormula "forall x in {1,2,3,4,5}: x + 1 > x"
        `shouldBe` Right
          (FQuant Forall "x" (Just [1 .. 5]) (FCmp CGt (TArith Add (TVar "x") (TNum 1)) (TVar "x")))
    it "accepts ∀x ∈ {…}. and range syntax identically" $
      parseFormula "∀x ∈ {1..5}. x + 1 > x"
        `shouldBe` parseFormula "forall x in {1,2,3,4,5}: x + 1 > x"
    it "parses the even/odd model formula" $
      parseFormula "forall x. Even(x) -> !Odd(x)"
        `shouldBe` Right
          (FQuant Forall "x" Nothing (FBin OpImplies (FPred "Even" [TVar "x"]) (FNot (FPred "Odd" [TVar "x"]))))
    it "extends a quantifier body as far as possible" $
      parseFormula "exists x. P(x) & Q(x)"
        `shouldBe` Right (FQuant Exists "x" Nothing (FBin OpAnd (FPred "P" [TVar "x"]) (FPred "Q" [TVar "x"])))
    it "expands several binders" $
      parseFormula "forall x, y in {1, 2}. x <= y"
        `shouldBe` Right (FQuant Forall "x" (Just [1, 2]) (FQuant Forall "y" (Just [1, 2]) (FCmp CLe (TVar "x") (TVar "y"))))
    it "uses arithmetic precedence and unary minus" $
      parseFormula "1 + 2 * -3 = x - y - 1"
        `shouldBe` Right
          ( FCmp CEq
              (TArith Add (TNum 1) (TArith Mul (TNum 2) (TNeg (TNum 3))))
              (TArith Sub (TArith Sub (TVar "x") (TVar "y")) (TNum 1))
          )
    it "distinguishes parenthesised terms from parenthesised formulas" $ do
      parseFormula "(x + 1) * 2 > 3" `shouldSatisfy` either (const False) (const True)
      parseFormula "(P(x) | Q(x)) & R(x)" `shouldSatisfy` either (const False) (const True)
    it "normalises domains" $
      parseFormula "exists x in {3, 1, 2, 2, -1..0}. P(x)"
        `shouldBe` Right (FQuant Exists "x" (Just [-1, 0, 1, 2, 3]) (FPred "P" [TVar "x"]))
    it "rejects a bare identifier as a formula" $
      parseFormula "forall x. x" `shouldSatisfy` either (const True) (const False)
    it "round-trips through the Unicode printer" $
      forAll (resize 8 (genFormula ["x", "y"])) $ \f ->
        parseFormula (prettyFormula Unicode f) === Right f
    it "round-trips through the ASCII printer" $
      forAll (resize 8 (genFormula ["x", "y"])) $ \f ->
        parseFormula (prettyFormula Ascii f) === Right f
    it "prints the even/odd formula in Unicode" $
      (prettyFormula Unicode <$> parseFormula "forall x. Even(x) -> !Odd(x)")
        `shouldBe` Right "∀x. Even(x) → ¬Odd(x)"
    it "parenthesises a negated comparison" $
      (prettyFormula Unicode <$> parseFormula "!(x = 0)") `shouldBe` Right "¬(x = 0)"
    it "parenthesises a quantifier followed by more text" $
      prettyFormula Unicode (FBin OpAnd (FQuant Forall "x" Nothing (FPred "P" [TVar "x"])) (FConst True))
        `shouldBe` "(∀x. P(x)) ∧ ⊤"
