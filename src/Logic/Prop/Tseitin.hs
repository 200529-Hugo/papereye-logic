-- | The Tseitin transformation: a CNF of linear size that is
-- /equisatisfiable/ with the input (not equivalent: it has extra
-- variables).
--
-- Every non-literal subformula ψ gets a fresh variable x_ψ together with
-- clauses expressing x_ψ ↔ ψ in terms of the variables of its children.
-- A final unit clause asserts the variable of the whole formula. Every model
-- of the input extends uniquely to a model of the output, and every model of
-- the output restricted to the original variables is a model of the input
-- (docs/proofs/04-tseitin.md).
module Logic.Prop.Tseitin
  ( TseitinResult (..)
  , tseitin
  , freshNames
  ) where

import qualified Data.Set as Set
import Logic.Prop.NormalForm (Clause, Literal (..), negateLiteral)
import Logic.Prop.Syntax

data TseitinResult = TseitinResult
  { tsClauses :: [Clause]
  , tsFreshVars :: [Var]
  -- ^ The auxiliary variables, in order of introduction.
  , tsRoot :: Literal
  }
  deriving stock (Eq, Show)

-- | An infinite supply of names τ1, τ2, … that avoid the given variables.
-- (τ is a letter, so the names can be printed and parsed back.)
freshNames :: [Var] -> [Var]
freshNames used = filter (`Set.notMember` s) ["τ" ++ show i | i <- [1 :: Int ..]]
  where
    s = Set.fromList used

-- State threaded through the translation: remaining fresh names, fresh
-- names used (reversed) and clauses emitted (reversed).
data St = St [Var] [Var] [Clause]

tseitin :: Prop -> TseitinResult
tseitin p =
  let (root, St _ used cls) = go p (St (freshNames (variables p)) [] [])
   in TseitinResult (reverse ([root] : cls)) (reverse used) root
  where
    go :: Prop -> St -> (Literal, St)
    go q st = case q of
      Var v -> (Literal v True, st)
      Not a -> let (l, st') = go a st in (negateLiteral l, st')
      Const b ->
        let (x, st') = fresh st
         in (x, emit [[if b then x else negateLiteral x]] st')
      And a b -> gate a b st $ \x la lb ->
        [[n x, la], [n x, lb], [x, n la, n lb]]
      Or a b -> gate a b st $ \x la lb ->
        [[n x, la, lb], [x, n la], [x, n lb]]
      Implies a b -> gate a b st $ \x la lb ->
        [[n x, n la, lb], [x, la], [x, n lb]]
      Iff a b -> gate a b st $ \x la lb ->
        [[n x, n la, lb], [n x, la, n lb], [x, la, lb], [x, n la, n lb]]
      Xor a b -> gate a b st $ \x la lb ->
        [[n x, la, lb], [n x, n la, n lb], [x, n la, lb], [x, la, n lb]]

    gate a b st mk =
      let (la, st1) = go a st
          (lb, st2) = go b st1
          (x, st3) = fresh st2
       in (x, emit (mk x la lb) st3)

    n = negateLiteral

    fresh (St (v : vs) used cls) = (Literal v True, St vs (v : used) cls)
    fresh (St [] _ _) = error "tseitin: fresh-name supply exhausted"

    emit cs (St vs used cls) = St vs used (reverse cs ++ cls)
