-- | Generators for benchmark instances.
module Logic.SAT.Generate
  ( randomKSat
  , pigeonhole
  , pairDisjunction
  ) where

import Logic.Prop.Syntax
import Logic.Random
import Logic.SAT.CNF

-- | A uniform random k-SAT instance with n variables and m clauses: every
-- clause has k distinct variables, each negated with probability 1/2.
randomKSat :: Int -> Int -> Int -> Gen -> (CNF, Gen)
randomKSat k n m g0
  | k > n && m > 0 = error "randomKSat: k exceeds the number of variables"
  | otherwise = go m [] g0
  where
    go 0 acc g = (CNF n (reverse acc), g)
    go i acc g =
      let (vs, g1) = sampleDistinct k (1, n) g
          (signs, g2) = coins k g1
       in go (i - 1) (zipWith (\v s -> if s then v else negate v) vs signs : acc) g2
    coins 0 g = ([], g)
    coins j g = let (b, g') = bernoulli g; (bs, g'') = coins (j - 1 :: Int) g' in (b : bs, g'')

-- | The pigeonhole principle PHP(p, h): p pigeons in h holes, no two in the
-- same hole. Unsatisfiable iff p > h, and exponentially hard for resolution
-- (hence for DPLL) when p = h + 1.
--
-- Variable x(i, j) = "pigeon i sits in hole j" has index (i − 1)·h + j.
pigeonhole :: Int -> Int -> CNF
pigeonhole p h = CNF (p * h) (atLeastOne ++ atMostOne)
  where
    x i j = (i - 1) * h + j
    atLeastOne = [[x i j | j <- [1 .. h]] | i <- [1 .. p]]
    atMostOne = [[negate (x i j), negate (x i' j)] | j <- [1 .. h], i <- [1 .. p], i' <- [i + 1 .. p]]

-- | (a1 ∧ b1) ∨ (a2 ∧ b2) ∨ … ∨ (ak ∧ bk): the textbook family whose CNF by
-- distribution has 2^k clauses, while the Tseitin CNF stays linear.
pairDisjunction :: Int -> Prop
pairDisjunction k = disj [And (Var ("a" ++ show i)) (Var ("b" ++ show i)) | i <- [1 .. k]]
