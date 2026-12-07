# 00. Preliminaries

## Syntax

Let $V$ be a set of variable names. The set $\mathcal{F}$ of **propositional formulas** is the smallest set such that

- $\top, \bot \in \mathcal{F}$ and $x \in \mathcal{F}$ for every $x \in V$;
- if $\varphi \in \mathcal{F}$ then $\neg\varphi \in \mathcal{F}$;
- if $\varphi, \psi \in \mathcal{F}$ then $\varphi \circ \psi \in \mathcal{F}$
  for $\circ \in \{\wedge, \vee, \oplus, \to, \leftrightarrow\}$.

This is the Haskell type `Prop`. Because $\mathcal{F}$ is inductively defined, we can prove properties by **structural
induction** and define functions by **structural recursion**.

- The **size** $\lvert\varphi\rvert$ is the number of
  nodes: $\lvert\top\rvert = \lvert\bot\rvert = \lvert x\rvert = 1$, $\lvert\neg\varphi\rvert = 1 + \lvert\varphi\rvert$
  and $\lvert\varphi\circ\psi\rvert = 1 + \lvert\varphi\rvert + \lvert\psi\rvert$ (`size`).
- $\mathrm{var}(\varphi)$ is the set of variables occurring in $\varphi$ (`variables`).

## Semantics

An **assignment** is a function $\sigma : V \to \{0, 1\}$. The value $[\![\varphi]\!]_\sigma \in \{0,1\}$ is defined by
structural recursion:

$$
\begin{aligned}
[\![\top]\!]_\sigma &= 1 & [\![\bot]\!]_\sigma &= 0 & [\![x]\!]_\sigma &= \sigma(x) \\
[\![\neg\varphi]\!]_\sigma &= 1 - [\![\varphi]\!]_\sigma &
[\![\varphi\wedge\psi]\!]_\sigma &= \min([\![\varphi]\!]_\sigma, [\![\psi]\!]_\sigma) &
[\![\varphi\vee\psi]\!]_\sigma &= \max([\![\varphi]\!]_\sigma, [\![\psi]\!]_\sigma) \\
[\![\varphi\oplus\psi]\!]_\sigma &= [\![\varphi]\!]_\sigma \ne [\![\psi]\!]_\sigma &
[\![\varphi\to\psi]\!]_\sigma &= \max(1-[\![\varphi]\!]_\sigma, [\![\psi]\!]_\sigma) &
[\![\varphi\leftrightarrow\psi]\!]_\sigma &= [\![\varphi]\!]_\sigma = [\![\psi]\!]_\sigma
\end{aligned}
$$

`evalTotal` implements exactly this recursion, one equation per constructor. The finite map that represents $\sigma$ in
the code gives unassigned variables the value 0. This never matters in the proofs, because every result there concerns
assignments that cover the relevant variables.

**Lemma 0.1 (coincidence).** If $\sigma(x) = \tau(x)$ for all $x \in \mathrm{var}(\varphi)$,
then $[\![\varphi]\!]_\sigma = [\![\varphi]\!]_\tau$.

*Proof.* Structural induction. For a variable $x \in \mathrm{var}(\varphi)$, both sides are $\sigma(x) = \tau(x)$.
Constants do not depend on the assignment. For compound formulas, the variables of the subformulas are included
in $\mathrm{var}(\varphi)$, so the induction hypothesis applies to them, and the value is computed from the subformula
values in the same way on both sides.

So only the values on $\mathrm{var}(\varphi)$ matter, and there are $2^{\lvert \mathrm{var}(\varphi)\rvert}$ relevant
assignments. This justifies deciding semantic questions by enumeration.

## Semantic notions

- $\sigma$ is a **model** of $\varphi$ ($\sigma \models \varphi$) if $[\![\varphi]\!]_\sigma = 1$.
- $\varphi$ is **satisfiable** if it has a model, a **tautology** if every assignment is a model and a **contradiction**
  if none is.
- $\varphi$ and $\psi$ are **equivalent** ($\varphi \equiv \psi$) if $[\![\varphi]\!]_\sigma = [\![\psi]\!]_\sigma$ for
  every $\sigma$.
- $\varphi$ and $\psi$ are **equisatisfiable** if both are satisfiable or both are not.

By Lemma 0.1 it suffices to check the $2^n$ assignments of $\mathrm{var}(\varphi)\cup\mathrm{var}(\psi)$.
`Logic.Prop.Semantics` does exactly that. Its correctness follows directly from the definitions and Lemma 0.1.

**Lemma 0.2 (duality).** $\varphi$ is a tautology iff $\neg\varphi$ is a contradiction.
*Proof:* $[\![\neg\varphi]\!]_\sigma = 0 \iff [\![\varphi]\!]_\sigma = 1$. $\square$

**Lemma 0.3 (equivalence as a tautology).** $\varphi\equiv\psi$ iff $\varphi\oplus\psi$ is a contradiction.
*Proof:* $[\![\varphi\oplus\psi]\!]_\sigma = 1$ iff the two values differ. $\square$ The CLI command `equiv` uses this
lemma: a model of $\varphi\oplus\psi$ is a counterexample to the equivalence.

## Compositionality

A **context** $C[\cdot]$ is a formula with exactly one hole. $C[\psi]$ is the result of putting $\psi$ in the hole.

**Lemma 0.4 (replacement).** If $\psi \equiv \psi'$ then $C[\psi] \equiv C[\psi']$ for every context $C$.

*Proof.* Induction on the depth of the hole. If $C = [\cdot]$, the claim is the assumption. Otherwise $C$
is $\neg C'$, $C' \circ \chi$ or $\chi \circ C'$ for a shallower context $C'$. By the induction
hypothesis, $[\![C'[\psi]]\!]_\sigma = [\![C'[\psi']]\!]_\sigma$ for every $\sigma$. The value of $C$ is computed from
that value and $[\![\chi]\!]_\sigma$ by the same function on both sides. $\square$

Lemma 0.4 is what allows the simplifier (proof 03) to rewrite subformulas anywhere in a formula.
