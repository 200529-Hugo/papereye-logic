# 02. Normal forms

## Definitions

- A **literal** is $x$ or $\neg x$ for a variable $x$. The complement $\bar\ell$ is $\neg x$ for $\ell = x$ and $x$
  for $\ell = \neg x$.
- A formula is in **negation normal form (NNF)** if it is built from literals, $\top$, $\bot$, $\wedge$ and $\vee$
  only (`isNNF`).
- A **clause** is a finite set of literals and denotes their disjunction. The empty clause denotes $\bot$. A **clause
  set** $S$ denotes the conjunction of its clauses: $[\![S]\!]_\sigma = 1$ iff every $C \in S$ contains a literal true
  under $\sigma$. The empty set denotes $\top$.
- Dually, a **cube** is a set of literals denoting their conjunction (empty cube: $\top$). A **cube set** denotes the
  disjunction of its cubes (empty set: $\bot$).
- A formula is in **CNF** if it is a conjunction of clauses, and in **DNF** if it is a disjunction of cubes (`isCNF`,
  `isDNF`).

## NNF

`toNNF` is $\mathrm{nnf}(1, \cdot)$, where $\mathrm{nnf}(p, \varphi)$ is defined by recursion on $\varphi$ and is meant
to be an NNF of $\varphi$ if $p = 1$ and of $\neg\varphi$ if $p = 0$. For
example: $\mathrm{nnf}(0, \varphi \wedge \psi) = \mathrm{nnf}(0,\varphi) \vee \mathrm{nnf}(0,\psi)$, $\mathrm{nnf}(1, \varphi\to\psi) = \mathrm{nnf}(0,\varphi)\vee\mathrm{nnf}(1,\psi)$
and $\mathrm{nnf}(1, \varphi\leftrightarrow\psi) = (\mathrm{nnf}(0,\varphi)\vee\mathrm{nnf}(1,\psi)) \wedge (\mathrm{nnf}(1,\varphi)\vee\mathrm{nnf}(0,\psi))$.

**Theorem 2.1.** For
all $\varphi$: $\mathrm{nnf}(1,\varphi) \equiv \varphi$, $\mathrm{nnf}(0,\varphi) \equiv \neg\varphi$, and both are in
NNF.

*Proof.* Simultaneous structural induction on $\varphi$, for both polarities at once.

- *Constants and variables.* $\mathrm{nnf}(p, \top)$ is $\top$ or $\bot$ as required, and $\mathrm{nnf}(0, x) = \neg x$
  is a literal.
- *Negation.* $\mathrm{nnf}(p, \neg\varphi) = \mathrm{nnf}(1-p, \varphi)$. By the induction hypothesis it is equivalent
  to $\varphi$ (if $p = 0$, as $\neg\neg\varphi \equiv \varphi$) or to $\neg\varphi$ (if $p = 1$). It is in NNF.
- *Conjunction, disjunction.* With $p = 1$ by the induction hypothesis. With $p = 0$ by De
  Morgan: $\neg(\varphi\wedge\psi) \equiv \neg\varphi\vee\neg\psi$, and dually.
- *Implication.* $\varphi\to\psi \equiv \neg\varphi\vee\psi$ and $\neg(\varphi\to\psi) \equiv \varphi\wedge\neg\psi$.
- *Biconditional.* $\varphi\leftrightarrow\psi \equiv (\neg\varphi\vee\psi)\wedge(\varphi\vee\neg\psi)$
  and $\neg(\varphi\leftrightarrow\psi) \equiv \varphi\oplus\psi \equiv (\varphi\vee\psi)\wedge(\neg\varphi\vee\neg\psi)$,
  both checked by truth table. $\oplus$ is handled the same way with the polarities swapped.

In every case the result is built with $\wedge$/$\vee$ from NNF parts, so it is in NNF. Replacing subformulas by
equivalent ones is justified by Lemma 0.4. $\square$

*Size.* Every case except ↔/⊕ uses each recursive result once,
so $\lvert\mathrm{nnf}(p,\varphi)\rvert \le 2\lvert\varphi\rvert$ (each negation of a variable adds a node). ↔ and ⊕ use
each operand twice, so a chain of $k$ nested biconditionals can grow by a factor $2^k$.

## CNF by distribution

`clausesOf` first takes the NNF and then computes a clause set $\mathrm{cl}(\varphi)$ by recursion. Every intermediate
set is normalised: clauses that contain a complementary pair are removed, and duplicates disappear because these are
sets.

$$
\begin{aligned}
\mathrm{cl}(\top) &= \emptyset & \mathrm{cl}(\bot) &= \{\emptyset\} & \mathrm{cl}(\ell) &= \{\{\ell\}\}\\
\mathrm{cl}(\varphi\wedge\psi) &= \mathrm{cl}(\varphi)\cup\mathrm{cl}(\psi) &
\mathrm{cl}(\varphi\vee\psi) &= \{\,C\cup D \mid C\in\mathrm{cl}(\varphi), D\in\mathrm{cl}(\psi), C\cup D \text{ has no pair } \ell,\bar\ell\,\}
\end{aligned}
$$

Finally, if $\emptyset \in \mathrm{cl}(\varphi)$, the result is $\{\emptyset\}$.

**Lemma 2.2 (distribution).** For clause
sets $S, T$: $[\![S]\!]_\sigma \vee [\![T]\!]_\sigma = [\![\{C\cup D \mid C\in S, D\in T\}]\!]_\sigma$.

*Proof.* ($\Rightarrow$) Say $[\![S]\!]_\sigma = 1$. Then every $C \in S$ has a true literal, so every $C\cup D$ has
one. The case $[\![T]\!]_\sigma = 1$ is symmetric. ($\Leftarrow$) Suppose both sides of the disjunction are 0. Then
some $C_0 \in S$ and some $D_0 \in T$ have no true literal, so $C_0 \cup D_0$ has none and the right-hand side is
0. $\square$

**Lemma 2.3 (normalisation).** Removing a clause that contains $\ell$ and $\bar\ell$ does not change the denotation,
since such a clause is true under every $\sigma$. If $\emptyset \in S$
then $[\![S]\!]_\sigma = 0 = [\![\{\emptyset\}]\!]_\sigma$. $\square$

**Theorem 2.4.** $\mathrm{cl}(\varphi) \equiv \varphi$ for every NNF $\varphi$. Hence `toCNF` $\varphi \equiv \varphi$,
and the result is in CNF.

*Proof.* Structural induction on the NNF. Constants and literals hold by definition.
For $\wedge$: $[\![S\cup T]\!] = [\![S]\!]\wedge[\![T]\!]$, because a clause set is a conjunction and set union of
conjuncts is idempotent. For $\vee$: Lemma 2.2 plus Lemma 2.3. Together with Theorem
2.1, $\mathrm{cl}(\mathrm{nnf}(1,\varphi)) \equiv \varphi$. The output `clausesToProp` is a conjunction of disjunctions
of literals, with $\top$ for the empty set and $\bot$ for the empty clause, so it is in CNF by the definition of
`isCNF`. $\square$

The DNF construction is the exact dual: swap ∧/∨ and ⊤/⊥, read cubes for clauses, and remove contradictory
cubes $\{\ell,\bar\ell,\dots\}$, which denote ⊥. Theorem 2.4 holds with the same proof.

## The blow-up is unavoidable

**Theorem 2.5.** Let $\varphi_k = (a_1\wedge b_1)\vee\dots\vee(a_k\wedge b_k)$ with $2k$ distinct variables. Every CNF
equivalent to $\varphi_k$ has at least $2^k$ clauses.

*Proof.* It suffices to prove the claim for clause *sets*: a CNF formula with repeated clauses or $\bot$ clauses has at
least as many clauses as its set of clauses $S$, and is equivalent to $S$. Let $S$ be a clause set
with $S\equiv\varphi_k$. Every clause $C\in S$ is implied by $\varphi_k$, because $S$ is a conjunction that is true
wherever $\varphi_k$ is.

A *choice* is a function $f$ that picks $f(i)\in\{a_i,b_i\}$ for each $i$. Let $\sigma_f$ make each $f(i)$ false and
every other variable true. Every pair then contains a false variable, so $[\![\varphi_k]\!]_{\sigma_f}=0$, and some
clause $C_f\in S$ is false under $\sigma_f$. All literals of $C_f$ are therefore false under $\sigma_f$: its positive
literals are among $f(1),\dots,f(k)$ and its negative literals are negations of true variables.

*Claim: $f(i) \in C_f$ for every $i$.* Suppose not, for some $i$. Let $\tau$ be $\sigma_f$ with $f(i)$ set to true, so
both $a_i$ and $b_i$ are true and $[\![\varphi_k]\!]_\tau = 1$. Compare the literals of $C_f$ under $\tau$:

- its positive literals are among the $f(j)$ with $j\ne i$, and these are still false;
- its negative literals negate variables that were true under $\sigma_f$, and these are still true, so the literals are
  still false;
- $\neg f(i)\notin C_f$, because it is true under $\sigma_f$ while all literals of $C_f$ are false there.

So $C_f$ is false under $\tau$, which contradicts $\varphi_k \models C_f$.

So the positive part of $C_f$ is exactly $\{f(1),\dots,f(k)\}$. Different choices give different positive parts and
therefore different clauses. There are $2^k$ choices, so $\lvert S\rvert\ge 2^k$. $\square$

`clausesOf` attains this bound: it produces exactly the $2^k$ clauses $f(1)\vee\dots\vee f(k)$ (tested in
`NormalFormSpec`, "grows exponentially on the pair family"). The Tseitin transformation avoids it by giving up
equivalence (proof 04).
