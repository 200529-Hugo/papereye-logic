module SATSpec (spec) where

import qualified Data.IntMap.Strict as IntMap
import Data.List (nub)
import Data.Maybe (isJust)
import Generators
import Logic.Prop.Eval
import Logic.Prop.NormalForm
import Logic.Prop.Semantics
import Logic.Prop.Syntax
import Logic.Prop.Tseitin
import Logic.Random
import Logic.SAT.BruteForce
import Logic.SAT.CNF
import Logic.SAT.DPLL
import Logic.SAT.Dimacs
import Logic.SAT.Generate
import Test.Hspec
import Test.QuickCheck

configs :: [DPLLConfig]
configs = [DPLLConfig h pl | h <- [minBound .. maxBound], pl <- [True, False]]

spec :: Spec
spec = do
  describe "brute force" $ do
    it "finds the first model in binary counting order" $
      srModel (bruteForceCNF (CNF 2 [[1, 2]])) `shouldBe` Just (IntMap.fromList [(1, False), (2, True)])
    it "rejects the empty clause" $
      srModel (bruteForceCNF (CNF 1 [[]])) `shouldBe` Nothing
    it "accepts the empty clause set" $
      isJust (srModel (bruteForceCNF (CNF 0 []))) `shouldBe` True
    it "on a formula agrees with the truth table" $
      forAllProp $ \p -> fst (bruteForceProp p) === firstModel p
    it "returns models that satisfy the clauses" $
      forAll genCNF $ \cnf -> maybe True (`satisfiesCNF` cnf) (srModel (bruteForceCNF cnf))

  describe "DPLL (docs/proofs/05-dpll.md)" $ do
    it "agrees with brute force for every heuristic (completeness)" $
      forAll genCNF $ \cnf ->
        let expected = isJust (srModel (bruteForceCNF cnf))
         in conjoin [isJust (srModel (dpllWith c cnf)) === expected | c <- configs]
    it "returns total models that satisfy every clause (soundness)" $
      forAll genCNF $ \cnf ->
        conjoin
          [ case srModel (dpllWith c cnf) of
              Nothing -> property True
              Just m -> IntMap.keys m === [1 .. cnfNumVars cnf] .&&. satisfiesCNF m cnf
          | c <- configs
          ]
    it "decides formulas through the Tseitin CNF" $
      forAllProp $ \p ->
        let vs = variables p
            (cnf, enc) = encodeClauses vs (tsClauses (tseitin p))
         in case srModel (dpll cnf) of
              Nothing -> property (not (isSatisfiable p))
              Just m -> property (evalTotal (decodeModel enc vs m) p)
    it "decides formulas through the distribution CNF" $
      forAllProp $ \p ->
        let (cnf, _) = encodeClauses (variables p) (clausesOf p)
         in isJust (srModel (dpll cnf)) === isSatisfiable p
    it "agrees with brute force on random 3-SAT around the threshold" $
      forAll (chooseInt (0, 10000)) $ \seed ->
        let (cnf, _) = randomKSat 3 12 51 (mkGen (fromIntegral seed))
         in isJust (srModel (dpll cnf)) === isJust (srModel (bruteForceCNF cnf))
    it "proves the pigeonhole principle PHP(h+1, h) for small h" $
      [isJust (srModel (dpll (pigeonhole (h + 1) h))) | h <- [1 .. 5]] `shouldBe` replicate 5 False
    it "finds a placement for PHP(h, h)" $
      [isJust (srModel (dpll (pigeonhole h h))) | h <- [1 .. 5]] `shouldBe` replicate 5 True
    it "solves a unit-propagation-only instance without decisions" $
      stDecisions (srStats (dpll (CNF 3 [[1], [-1, 2], [-2, 3]]))) `shouldBe` 0

  describe "random generator" $ do
    it "is reproducible from a seed" $
      fst (randomKSat 3 20 80 (mkGen 7)) `shouldBe` fst (randomKSat 3 20 80 (mkGen 7))
    it "draws k distinct variables per clause" $
      all (\c -> length c == 3 && length (nub (map abs c)) == 3) (cnfClauses (fst (randomKSat 3 5 200 (mkGen 1))))

  describe "DIMACS" $ do
    it "parses a file with comments and multi-line clauses" $
      parseDimacs "c hello\np cnf 3 2\n1 -3\n0 2 3 -1 0\n"
        `shouldBe` Right (CNF 3 [[1, -3], [2, 3, -1]])
    it "stops at a SATLIB '%' line" $
      parseDimacs "p cnf 1 1\n1 0\n%\n0\n" `shouldBe` Right (CNF 1 [[1]])
    it "round-trips through the renderer" $
      forAll genCNF $ \cnf -> parseDimacs (renderDimacs ["test"] cnf) === Right cnf
    it "rejects literals beyond the declared variables" $
      parseDimacs "p cnf 2 1\n1 3 0\n" `shouldSatisfy` either (const True) (const False)
    it "rejects a wrong clause count" $
      parseDimacs "p cnf 2 2\n1 0\n" `shouldSatisfy` either (const True) (const False)
    it "rejects a missing header" $
      parseDimacs "1 2 0\n" `shouldSatisfy` either (const True) (const False)
