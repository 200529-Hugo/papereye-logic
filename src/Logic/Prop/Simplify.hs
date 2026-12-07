-- | Simplification by terminating rewrite rules.
--
-- Every rule is a classical equivalence (so simplification is sound) and
-- every rule strictly decreases the number of syntax-tree nodes (so
-- simplification terminates after at most |φ| rewrites). Both facts are
-- proved in docs/proofs/03-simplification.md.
--
-- The simplifier is deliberately /not/ a minimiser: it removes constants,
-- double negations, duplicates, complements and absorbed subformulas, but it
-- does not search for a smallest equivalent formula (that problem is
-- coNP-hard in general).
module Logic.Prop.Simplify
  ( Rule (..)
  , ruleName
  , Step (..)
  , rewriteRoot
  , rewriteOnce
  , simplifySteps
  , simplify
  , isSimplified
  ) where

import Logic.Prop.Syntax

-- | The rule families, named as in the documentation.
data Rule
  = ConstantNegation
  | DoubleNegation
  | Identity
  | Annihilation
  | Idempotence
  | Complement
  | Absorption
  | XorConstant
  | XorSelf
  | ImplicationConstant
  | ImplicationSelf
  | BiconditionalConstant
  | BiconditionalSelf
  deriving stock (Eq, Show, Enum, Bounded)

ruleName :: Rule -> String
ruleName r = case r of
  ConstantNegation -> "constant negation"
  DoubleNegation -> "double negation"
  Identity -> "identity"
  Annihilation -> "annihilation"
  Idempotence -> "idempotence"
  Complement -> "complement"
  Absorption -> "absorption"
  XorConstant -> "xor with constant"
  XorSelf -> "xor with itself"
  ImplicationConstant -> "implication with constant"
  ImplicationSelf -> "implication with itself"
  BiconditionalConstant -> "biconditional with constant"
  BiconditionalSelf -> "biconditional with itself"

-- | One rewrite: the rule, the redex, its replacement and the whole formula
-- after the rewrite.
data Step = Step
  { stepRule :: Rule
  , stepRedex :: Prop
  , stepContractum :: Prop
  , stepResult :: Prop
  }
  deriving stock (Eq, Show)

top, bot :: Prop
top = Const True
bot = Const False

-- | @complementary a b@ holds when one is the negation of the other.
complementary :: Prop -> Prop -> Bool
complementary a (Not b) | a == b = True
complementary (Not a) b | a == b = True
complementary _ _ = False

-- | Apply a rule at the root of a formula, if one matches.
rewriteRoot :: Prop -> Maybe (Rule, Prop)
rewriteRoot p = case p of
  Not (Const b) -> Just (ConstantNegation, Const (not b))
  Not (Not a) -> Just (DoubleNegation, a)
  And a b
    | b == top -> Just (Identity, a)
    | a == top -> Just (Identity, b)
    | a == bot || b == bot -> Just (Annihilation, bot)
    | a == b -> Just (Idempotence, a)
    | complementary a b -> Just (Complement, bot)
    | absorbs OpOr a b -> Just (Absorption, a)
    | absorbs OpOr b a -> Just (Absorption, b)
  Or a b
    | b == bot -> Just (Identity, a)
    | a == bot -> Just (Identity, b)
    | a == top || b == top -> Just (Annihilation, top)
    | a == b -> Just (Idempotence, a)
    | complementary a b -> Just (Complement, top)
    | absorbs OpAnd a b -> Just (Absorption, a)
    | absorbs OpAnd b a -> Just (Absorption, b)
  Xor a b
    | b == bot -> Just (XorConstant, a)
    | a == bot -> Just (XorConstant, b)
    | b == top -> Just (XorConstant, Not a)
    | a == top -> Just (XorConstant, Not b)
    | a == b -> Just (XorSelf, bot)
    | complementary a b -> Just (XorSelf, top)
  Implies a b
    | a == top -> Just (ImplicationConstant, b)
    | a == bot -> Just (ImplicationConstant, top)
    | b == top -> Just (ImplicationConstant, top)
    | b == bot -> Just (ImplicationConstant, Not a)
    | a == b -> Just (ImplicationSelf, top)
    | Not a == b -> Just (ImplicationSelf, b)
    | a == Not b -> Just (ImplicationSelf, b)
  Iff a b
    | b == top -> Just (BiconditionalConstant, a)
    | a == top -> Just (BiconditionalConstant, b)
    | b == bot -> Just (BiconditionalConstant, Not a)
    | a == bot -> Just (BiconditionalConstant, Not b)
    | a == b -> Just (BiconditionalSelf, top)
    | complementary a b -> Just (BiconditionalSelf, bot)
  _ -> Nothing
  where
    -- @absorbs op a b@: b is @a op x@ or @x op a@, so @a ∘ b@ reduces to a
    -- where ∘ is the dual connective.
    absorbs op a b = case viewBinary b of
      Just (op', x, y) -> op' == op && (x == a || y == a)
      Nothing -> False

-- | Rewrite the first redex in post-order (children before parents, left
-- before right). Returns 'Nothing' when the formula is in normal form.
rewriteOnce :: Prop -> Maybe Step
rewriteOnce p = case p of
  Not a -> ((\s -> s {stepResult = Not (stepResult s)}) <$> rewriteOnce a) `orElse` root
  _
    | Just (op, a, b) <- viewBinary p ->
        ( (\s -> s {stepResult = binary op (stepResult s) b}) <$> rewriteOnce a )
          `orElse` ( (\s -> s {stepResult = binary op a (stepResult s)}) <$> rewriteOnce b )
          `orElse` root
  _ -> root
  where
    root = (\(r, q) -> Step r p q q) <$> rewriteRoot p
    orElse (Just x) _ = Just x
    orElse Nothing y = y

-- | The full rewrite sequence to normal form.
simplifySteps :: Prop -> [Step]
simplifySteps p = case rewriteOnce p of
  Nothing -> []
  Just s -> s : simplifySteps (stepResult s)

-- | Simplify in one bottom-up pass. Equivalent to the final formula of
-- 'simplifySteps' but avoids re-searching for redexes.
simplify :: Prop -> Prop
simplify p = case p of
  Not a -> root (Not (simplify a))
  _ | Just (op, a, b) <- viewBinary p -> root (binary op (simplify a) (simplify b))
  _ -> p
  where
    -- Children are already in normal form. A root rewrite returns a child,
    -- a constant, or the negation of a child; only the last can contain a
    -- new redex, which is again at the root.
    root q = maybe q (root . snd) (rewriteRoot q)

-- | True when no rule applies anywhere in the formula.
isSimplified :: Prop -> Bool
isSimplified = maybe True (const False) . rewriteOnce
