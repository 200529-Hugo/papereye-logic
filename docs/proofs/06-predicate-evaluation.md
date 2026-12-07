# 06. Predicate evaluation over finite models

## Semantics

A **model** $\mathcal{M}$ consists of:

- an optional global domain $D\subseteq\mathbb{Z}$, finite;
- for each predicate symbol $P$ an interpretation $P^{\mathcal{M}}\subseteq\mathbb{Z}^k$. This is either listed (an
  extensional predicate) or given by a defining formula $\delta_P$ with parameters $y_1..y_k$, in which
  case $P^{\mathcal{M}} = \{\vec v \mid \mathcal{M}, [\vec y := \vec v] \models \delta_P\}$. This definition refers to
  the interpretations of the predicates used in $\delta_P$, so it is a definition by recursion on the *rank* of $P$ (
  Lemma 6.1). It is well-defined because the dependency graph is acyclic (validation condition 4 below).

An **environment** $\rho$ maps variables to integers.

Terms are evaluated in $\mathbb{Z}$: $[\![n]\!]_\rho = n$, $[\![x]\!]_\rho = \rho(x)$, and $+,-,\times$ and unary minus
are the integer operations.

Satisfaction ($\mathcal{M},\rho\models\varphi$) is the usual Tarski definition, restricted to finite domains:

- $\mathcal{M},\rho\models P(t_1..t_k)$ iff $([\![t_1]\!]_\rho, \dots, [\![t_k]\!]_\rho)\in P^{\mathcal{M}}$;
- $\mathcal{M},\rho\models t_1 \bowtie t_2$ iff $[\![t_1]\!]_\rho\bowtie[\![t_2]\!]_\rho$ in $\mathbb{Z}$,
  for $\bowtie\in\{=,\ne,<,>,\le,\ge\}$;
- connectives as in [00](00-preliminaries.md);
- $\mathcal{M},\rho\models\forall x\in E.\,\varphi$ iff $\mathcal{M},\rho[x:=v]\models\varphi$ for **all** $v\in E$,
  and $\exists$ likewise with **some** $v$. Here $E$ is the quantifier's explicit domain, or $D$ if none is given.

## Validation

`validateModel` and `validateClosedFormula` check, for each formula $\varphi$ and each defining formula $\delta_P$:

1. free variables: $\mathrm{FV}(\varphi) = \emptyset$ and $\mathrm{FV}(\delta_P)\subseteq\{y_1..y_k\}$;
2. every applied predicate exists and is applied with its arity;
3. every quantifier without an explicit domain occurs in a model with a domain;
4. the dependency graph of defined predicates ($P \to Q$ if $\delta_P$ applies $Q$) is acyclic;
5. the parameters $y_1..y_k$ of each defined predicate are pairwise distinct, so that the
   environment $[\vec y := \vec v]$ is well-defined.

The checks are syntactic. Conditions 1, 2, 3 and 5 take time linear in the file size apart from map and set
operations ($O(\log)$ each). The acyclicity check is one depth-first search that expands every predicate once and keeps
the current path in a set, so it takes $O((V + E)\log V)$ for $V$ defined predicates and $E$ dependency edges. In total
validation is $O(\lvert M\rvert \log \lvert M\rvert)$ for a file of size $\lvert M\rvert$. The remaining results assume
a model that passes validation.

## Termination

**Lemma 6.1.** For a validated model, environment $\rho$ and formula $\psi$
with $\mathrm{FV}(\psi) \subseteq \mathrm{dom}(\rho)$ that satisfies conditions 2 and 3, `evalFormula` terminates
on $(\rho, \psi)$.

The induction needs open formulas: a quantifier body has the bound variable free, and it is evaluated in an environment
that binds it. A closed formula (condition 1) in the empty environment is the special case used at the top level.

*Proof.* The dependency graph is finite and acyclic (condition 4), so every predicate has a finite *rank*: extensional
predicates have rank 0, and a defined predicate has rank 1 + the maximum rank of the predicates its body uses, with the
convention $\max\emptyset = 0$. The rank of a formula is the maximum rank of the predicates it applies, again $0$ if it
applies none. Order pairs (rank of the highest-ranked predicate application in the formula, size of the formula)
lexicographically. This order is well-founded.

- Recursive calls on subformulas, including the finitely many calls on a quantifier body, one per domain element,
  decrease the size and do not increase the rank.
- An application of a defined predicate $P$ evaluates $\delta_P$, whose predicates all have rank lower than $P$.
- Term evaluation is structural recursion on the term. Every variable of a term in $\psi$ is in $\mathrm{dom}(\rho)$,
  and a quantifier extends $\rho$ by its bound variable before evaluating the body, so the partial `evalTerm` never
  fails. A defining formula is evaluated in $[\vec y := \vec v]$, which binds all its free variables by condition 1.
- Domains are finite lists, so `all` and `any` terminate. $\square$

## Correctness

**Theorem 6.2.** For a validated model, every environment $\rho$ and every formula $\varphi$
with $\mathrm{FV}(\varphi) \subseteq \mathrm{dom}(\rho)$ that satisfies conditions 2 and 3: `evalFormula m ρ φ = True`
iff $\mathcal{M},\rho\models\varphi$.

*Proof.* Well-founded induction along the order of Lemma 6.1, case by case.

- *Comparisons and arithmetic.* `evalTerm` computes $[\![t]\!]_\rho$ with Haskell's `Integer`, which is exact (
  unbounded) integer arithmetic, so there is no overflow. The comparison operators are those of $\mathbb{Z}$.
- *Extensional predicates.* Set membership of the argument tuple.
- *Defined predicates.* The body is evaluated in the environment $[\vec y := \vec v]$, which matches the definition
  of $P^{\mathcal{M}}$ (induction hypothesis at lower rank). The fresh environment also prevents variable capture: free
  variables of the caller cannot leak into $\delta_P$.
- *Connectives.* Pointwise, exactly as in proof 00.
- *Quantifiers.* For $\forall x\in E.\,\varphi$, the code computes `all (\v -> eval (insert x v ρ) φ) E`, which is true
  iff $\varphi$ holds in $\rho[x:=v]$ for every element $v$ of the finite list $E$. `Map.insert` overwrites an outer
  binding of $x$, which gives the standard shadowing semantics. $\exists$ is the same with `any`. $\square$

**Corollary 6.3 (finite expansion).** $\forall x\in E.\,\varphi \;\equiv\; \bigwedge_{v\in E}\varphi[x:=v]$
and $\exists x\in E.\,\varphi \;\equiv\; \bigvee_{v\in E}\varphi[x:=v]$ for closed results, where $\varphi[x:=v]$
substitutes the numeral of $v$ for the free occurrences of $x$: `TNum v` for $v \ge 0$ and `TNeg (TNum |v|)`
for $v < 0$, since integer literals in the syntax tree are non-negative. (The test helper `substitute` writes `TNum v`
for every $v$; both evaluate to $v$.) For $E = \emptyset$ these are $\top$ and $\bot$.

*Proof.* Theorem 6.2 together with the substitution lemma $[\![\varphi[x:=v]]\!]_\rho = [\![\varphi]\!]_{\rho[x:=v]}$,
which holds by structural induction. Substitution stops at a quantifier that rebinds $x$, so no capture occurs: numerals
have no variables. $\square$

Tested by "∀ is the conjunction of its instances", "∃ is the disjunction of its instances" and "¬∀x.φ ≡ ∃x.¬φ".
Corollary 6.3 is also the basis of a possible later grounding to SAT (see docs/architecture.md).

## Witnesses and counterexamples

**Theorem 6.4.** Let `explain` return $(b, [(Q_1,x_1,v_1),\dots,(Q_r,x_r,v_r)])$ for a closed $\varphi$. Then $b$ is the
truth value of $\varphi$. Moreover, $\varphi = Q_1 x_1. Q_2 x_2 \dots \varphi_r$ (leading quantifiers), and for
each $j\le r$ the formula obtained by fixing $x_1..x_j$ to $v_1..v_j$ still has value $b$. If $b$ is false, each $Q_j$
is $\forall$ and $v_j$ is a counterexample. If $b$ is true, each $Q_j$ is $\exists$ and $v_j$ is a witness.

*Proof.* `explain` descends while the outermost quantifier is $\forall$ with expected value false, or $\exists$ with
expected value true. In both cases it picks the first $v$ in domain order for which the body has the expected value.
Such a $v$ exists by Theorem 6.2: a false $\forall$ has a falsifying instance and a true $\exists$ has a satisfying one.
Fixing $x := v$ gives the body the expected value by construction. Induction on $r$ completes the proof. $\square$

Tested by "explanations are correct: each binding keeps the formula's value".

## Complexity

Without defined predicates, the evaluation of $\varphi$ visits each node at most $\prod$ (sizes of the enclosing
domains) times, which is $O(\lvert D_{\max}\rvert^{q}\cdot\lvert\varphi\rvert)$ for quantifier depth $q$. An application
of a defined predicate costs one evaluation of its body (there is no memoisation), so the bound composes along the
acyclic dependency graph.
