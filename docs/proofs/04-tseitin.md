# 04. The Tseitin transformation

## Definition

For a formula $\varphi$, `tseitin` assigns to every subformula occurrence $\psi$ a literal $\lambda(\psi)$ and emits a
set of clauses $G(\psi)$:

| $\psi$             | $\lambda(\psi)$              | clauses $G(\psi)$                                                             |
|--------------------|------------------------------|-------------------------------------------------------------------------------|
| $x$                | $x$                          | none                                                                          |
| $\neg\alpha$       | $\overline{\lambda(\alpha)}$ | none                                                                          |
| $\top$ / $\bot$    | fresh $t$                    | $\{t\}$ / $\{\neg t\}$                                                        |
| $\alpha\circ\beta$ | fresh $t$                    | the gate clauses for $t \leftrightarrow (\lambda(\alpha)\circ\lambda(\beta))$ |

The gate clauses, with $a = \lambda(\alpha)$ and $b = \lambda(\beta)$, are:

| $\circ$           | clauses                                                                            |
|-------------------|------------------------------------------------------------------------------------|
| $\wedge$          | $\{\neg t, a\}, \{\neg t, b\}, \{t, \bar a, \bar b\}$                              |
| $\vee$            | $\{\neg t, a, b\}, \{t, \bar a\}, \{t, \bar b\}$                                   |
| $\to$             | $\{\neg t, \bar a, b\}, \{t, a\}, \{t, \bar b\}$                                   |
| $\leftrightarrow$ | $\{\neg t, \bar a, b\}, \{\neg t, a, \bar b\}, \{t, a, b\}, \{t, \bar a, \bar b\}$ |
| $\oplus$          | $\{\neg t, a, b\}, \{\neg t, \bar a, \bar b\}, \{t, \bar a, b\}, \{t, a, \bar b\}$ |

Fresh variables are taken from $\tau_1, \tau_2, \dots$, skipping names in $\mathrm{var}(\varphi)$, so they are distinct
from each other and from the variables of $\varphi$. The output
is $T(\varphi) = \bigcup_\psi G(\psi) \cup \{\{\lambda(\varphi)\}\}$.

## Gate lemma

**Lemma 4.1.** Let $c = a\circ b$. An assignment satisfies the gate clauses of $\circ$ if and only
if $\sigma(t) = [\![c]\!]_\sigma$.

*Proof.* Check the 8 combinations of $(t, a, b)$ for each $\circ$. For $\wedge$: the first two clauses say $t\to a$
and $t\to b$, the third says $(a\wedge b)\to t$, so together $t\leftrightarrow a\wedge b$.
For $\vee$: $t\to(a\vee b)$, $a\to t$ and $b\to t$. For $\to$: $t\to(\neg a\vee b)$, $\neg a\to t$ and $b \to t$.
For $\leftrightarrow$: the clauses exclude exactly the four rows where $t$ differs
from $(a\leftrightarrow b)$: $(t,a,b) = (1,1,0), (1,0,1), (0,0,0), (0,1,1)$. The same holds for $\oplus$ with the roles
swapped. $\square$

## Correctness

**Lemma 4.2.** If $\tau$ satisfies $\bigcup_\psi G(\psi)$, then $[\![\lambda(\psi)]\!]_\tau = [\![\psi]\!]_\tau$ for
every subformula occurrence $\psi$ of $\varphi$.

*Proof.* Structural induction on $\psi$.

- Variables: $\lambda(x) = x$.
- Negation: $[\![\overline{\lambda(\alpha)}]\!]_\tau = 1-[\![\lambda(\alpha)]\!]_\tau = 1-[\![\alpha]\!]_\tau$.
- Constants: the unit clause forces $t$ to the constant's value.
- Binary: by Lemma 4.1, $\tau(t) = [\![\lambda(\alpha)\circ\lambda(\beta)]\!]_\tau$, which by the induction hypothesis
  equals $[\![\alpha\circ\beta]\!]_\tau$. $\square$

**Theorem 4.3 (model correspondence).**

1. If $\tau\models T(\varphi)$, then $\tau\models\varphi$. In particular, the restriction of $\tau$
   to $\mathrm{var}(\varphi)$ is a model of $\varphi$.
2. If $\sigma\models\varphi$, then the
   extension $\sigma^+ = \sigma[t_\psi := [\![\psi]\!]_\sigma \text{ for every fresh } t_\psi]$ satisfies $T(\varphi)$.

Hence $\varphi$ and $T(\varphi)$ are equisatisfiable.

*Proof.* (1) By Lemma 4.2 and the root clause, $[\![\varphi]\!]_\tau = [\![\lambda(\varphi)]\!]_\tau = 1$. By Lemma 0.1
the value only depends on $\mathrm{var}(\varphi)$.

(2) Fresh variables do not occur in $\varphi$, so $\sigma^+$ agrees with $\sigma$ on $\mathrm{var}(\varphi)$ (Lemma
0.1). We show by structural induction that $[\![\lambda(\psi)]\!]_{\sigma^+} = [\![\psi]\!]_{\sigma}$ for every
subformula occurrence $\psi$, and that $\sigma^+$ satisfies $G(\psi)$.

- *Variables:* $\lambda(x) = x$ and $\sigma^+(x) = \sigma(x)$; $G(x)$ is empty.
- *Constants:* $\lambda(\top) = t_\top$ with $\sigma^+(t_\top) = [\![\top]\!]_\sigma = 1$ by the definition
  of $\sigma^+$, so the unit clause $\{t_\top\}$ holds; dually for $\bot$ with $\{\neg t_\bot\}$.
-

*Negation:* $[\![\overline{\lambda(\alpha)}]\!]_{\sigma^+} = 1 - [\![\lambda(\alpha)]\!]_{\sigma^+} = 1 - [\![\alpha]\!]_\sigma = [\![\neg\alpha]\!]_\sigma$
by the induction hypothesis; $G(\neg\alpha)$ is empty.

- *Binary* $\psi = \alpha\circ\beta$: $\sigma^+(t_\psi) = [\![\psi]\!]_\sigma$ by definition, and by the induction
  hypothesis this equals $[\![\lambda(\alpha)\circ\lambda(\beta)]\!]_{\sigma^+}$. So Lemma 4.1 shows that $\sigma^+$
  satisfies $G(\psi)$. The root clause holds because $[\![\varphi]\!]_\sigma = 1$. $\square$

Part 2 even gives a *unique* extension: by Lemma 4.2 every model of $T(\varphi)$ fixes the fresh variables to the values
of their subformulas. Equivalence does not hold in general: $T(\varphi)$ has extra variables, and an assignment that
gives a fresh variable the wrong value falsifies $T(\varphi)$ even when it satisfies $\varphi$. That is why the CLI
labels the Tseitin CNF "equisatisfiable … not equivalent".

Tested by "is equisatisfiable with the input", "has models that restrict to models of the input" and "extends every
model of the input to a model of the output".

## Size

**Theorem 4.4.** $T(\varphi)$ has at most $\lvert\varphi\rvert$ fresh variables and at most $4\lvert\varphi\rvert + 1$
clauses, each with at most 3 literals. The construction takes $O(\lvert\varphi\rvert \log\lvert\varphi\rvert)$ time.

*Proof.* Each node of the tree contributes at most one fresh variable and at most four clauses (binary nodes contribute
4 for ↔/⊕ and 3 otherwise, constants 1, variables and negations 0). Add 1 for the root clause. The traversal visits each
node once, and the fresh-name supply checks membership in a set of variable names with $O(\log n)$
comparisons. $\square$

The time bound counts a comparison of two names as one step. Counting characters instead, the
names $\tau_1, \dots, \tau_n$ have $O(\log n)$ digits, so a comparison costs $O(\log n)$ and the construction
takes $O(\lvert\varphi\rvert \log^2 \lvert\varphi\rvert)$ (for input variable names of bounded length).

Tested by "is linear: at most 4 clauses per connective plus one". On the family of proof 02 the Tseitin CNF has $6k-2$
clauses, against $2^k$ by distribution (see the research report).
