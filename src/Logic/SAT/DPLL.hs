-- | The Davis–Putnam–Logemann–Loveland (DPLL) procedure.
--
-- The solver works on a clause set and a partial assignment:
--
-- 1. /Unit propagation/: while some clause is a single literal l, make l
--    true, delete the clauses containing l and remove ¬l from the rest. An
--    empty clause is a conflict.
-- 2. /Pure literals/ (optional): a literal whose complement occurs nowhere
--    can be made true; this preserves satisfiability.
-- 3. If no clauses remain, the assignment is a model.
-- 4. Otherwise choose a literal l with the configured heuristic and try
--    l = true; if that fails, try l = false.
--
-- Soundness, completeness and termination are proved in
-- docs/proofs/05-dpll.md. The implementation favours clarity: each
-- simplification step rebuilds the clause list, which costs O(|F|) per
-- assigned literal. Watched literals and clause learning (CDCL) are outside
-- the scope of this project.
module Logic.SAT.DPLL
  ( Heuristic (..)
  , heuristicName
  , parseHeuristic
  , DPLLConfig (..)
  , defaultConfig
  , dpll
  , dpllWith
  , chooseLiteral
  ) where

import Data.List (minimumBy)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.Ord (Down (..), comparing)
import Logic.SAT.CNF

-- | Branching heuristics.
data Heuristic
  = FirstLiteral
  -- ^ The first literal of the first clause.
  | MostOccurrences
  -- ^ The literal occurring in most clauses.
  | MOMs
  -- ^ Maximum Occurrences in clauses of Minimum Size.
  | JeroslowWang
  -- ^ Maximise Σ 2^(−|c|) over the clauses c containing the literal.
  deriving stock (Eq, Show, Enum, Bounded)

heuristicName :: Heuristic -> String
heuristicName h = case h of
  FirstLiteral -> "first"
  MostOccurrences -> "occurrences"
  MOMs -> "moms"
  JeroslowWang -> "jw"

parseHeuristic :: String -> Maybe Heuristic
parseHeuristic s = lookup s [(heuristicName h, h) | h <- [minBound .. maxBound]]

data DPLLConfig = DPLLConfig
  { cfgHeuristic :: Heuristic
  , cfgPureLiterals :: Bool
  }
  deriving stock (Eq, Show)

defaultConfig :: DPLLConfig
defaultConfig = DPLLConfig MOMs True

dpll :: CNF -> SolveResult
dpll = dpllWith defaultConfig

-- | Run DPLL. A returned model assigns every variable 1..n.
dpllWith :: DPLLConfig -> CNF -> SolveResult
dpllWith cfg (CNF n cls0) =
  let (res, st) = search emptyStats IntMap.empty (map dedupe cls0)
   in SolveResult (completeModel n <$> res) st
  where
    dedupe = IntSet.toList . IntSet.fromList

    search :: Stats -> Model -> [[Int]] -> (Maybe Model, Stats)
    search st asg cls = case propagate st asg cls of
      Nothing' st1 -> (Nothing, st1 {stConflicts = stConflicts st1 + 1})
      Just' st1 asg1 cls1 ->
        let (st2, asg2, cls2) =
              if cfgPureLiterals cfg then pureLiterals st1 asg1 cls1 else (st1, asg1, cls1)
         in if null cls2
              then (Just asg2, st2)
              else
                let l = chooseLiteral (cfgHeuristic cfg) cls2
                    st3 = st2 {stDecisions = stDecisions st2 + 1}
                 in case search st3 (assignLit l asg2) (simplifyWith l cls2) of
                      (Just m, st4) -> (Just m, st4)
                      (Nothing, st4) ->
                        search st4 (assignLit (negate l) asg2) (simplifyWith (negate l) cls2)

    -- Unit propagation to a fixpoint, or a conflict.
    propagate :: Stats -> Model -> [[Int]] -> Propagation
    propagate st asg cls
      | any null cls = Nothing' st
      | otherwise = case [l | [l] <- cls] of
          (l : _) ->
            propagate
              st {stPropagations = stPropagations st + 1}
              (assignLit l asg)
              (simplifyWith l cls)
          [] -> Just' st asg cls

    pureLiterals st asg cls =
      let lits = IntSet.fromList (concat cls)
          pure' = [l | l <- IntSet.toList lits, not (IntSet.member (negate l) lits)]
       in if null pure'
            then (st, asg, cls)
            else
              let pset = IntSet.fromList pure'
               in ( st {stPureLiterals = stPureLiterals st + length pure'}
                  , IntMap.union (IntMap.fromList [(abs l, l > 0) | l <- pure']) asg
                  , filter (not . any (`IntSet.member` pset)) cls
                  )

data Propagation = Nothing' Stats | Just' Stats Model [[Int]]

assignLit :: Int -> Model -> Model
assignLit l = IntMap.insert (abs l) (l > 0)

-- | Make literal l true: drop satisfied clauses, remove ¬l elsewhere.
simplifyWith :: Int -> [[Int]] -> [[Int]]
simplifyWith l cls = [filter (/= negate l) c | c <- cls, l `notElem` c]

-- | Pick a branching literal from a non-empty list of non-empty clauses.
-- Ties are broken towards the smallest variable, positive first, so the
-- solver is deterministic.
chooseLiteral :: Heuristic -> [[Int]] -> Int
chooseLiteral h cls = case h of
  FirstLiteral -> case cls of
    ((l : _) : _) -> l
    _ -> error "chooseLiteral: no literals"
  MostOccurrences -> best (counts cls)
  MOMs ->
    let k = minimum (map length cls)
     in best (counts (filter ((== k) . length) cls))
  JeroslowWang ->
    best
      ( IntMap.fromListWith (+)
          [(l, 2 ** negate (fromIntegral (length c))) | c <- cls, l <- c] ::
          IntMap.IntMap Double
      )
  where
    counts cs = IntMap.fromListWith (+) [(l, 1 :: Int) | c <- cs, l <- c]
    best :: Ord a => IntMap.IntMap a -> Int
    best m =
      fst $
        minimumBy
          (comparing (\(l, score) -> (Down score, abs l, l < 0)))
          (IntMap.toList m)

