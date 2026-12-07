# 05. DPLL

## Setting

A **CNF** is a finite list $F$ of clauses over variables $1..n$. Its size $\lvert F\rvert$ is the total number of
literal occurrences. A literal is a non-zero integer, and $-\ell$ is its complement. A **partial assignment** $\alpha$
is a finite map from variables to truth values. $\alpha$ satisfies $F$ if every clause has a literal made true
by $\alpha$. $\mathrm{var}(F)$ is the set of variables occurring in $F$.

**Restriction.** For a literal $\ell$:
$$F|_\ell = \{\, C\setminus\{-\ell\} \mid C\in F,\ \ell\notin C \,\}$$
This is `simplifyWith`. Neither $\ell$ nor $-\ell$ occurs in $F|_\ell$,
so $\mathrm{var}(F|_\ell) \subseteq \mathrm{var}(F)\setminus\{\lvert\ell\rvert\}$.

**Algorithm** (`dpllWith`). $\mathrm{search}(\alpha, F)$:

1. *Propagate.* If $\emptyset\in F$, fail. If some clause is a single literal $\{\ell\}$, recurse
   on $(\alpha[\ell], F|_\ell)$.
2. *Pure literals* (optional). Let $P$ be the set of literals $\ell$ that occur in $F$ while $-\ell$ does not. Set them
   all and remove every clause containing one of them.
3. If $F = \emptyset$, return $\alpha$.
4. *Split.* Choose a literal $\ell$ occurring in $F$ (heuristic). Return $\mathrm{search}(\alpha[\ell], F|_\ell)$ if it
   succeeds, otherwise $\mathrm{search}(\alpha[-\ell], F|_{-\ell})$.

The top-level call is $\mathrm{search}(\emptyset, F_0)$. A returned partial model is completed by setting every
unassigned variable to false (`completeModel`).

## Lemmas

**Lemma 5.1 (restriction).** Let $\ell$ be a literal.

- (a) If $\sigma\models F$ and $\sigma(\ell) = 1$, then $\sigma\models F|_\ell$.
- (b) If $\sigma\models F|_\ell$, then $\sigma[\ell := 1]\models F$.

*Proof.* (a) A clause of $F|_\ell$ is $C\setminus\{-\ell\}$ for some $C\in F$ with $\ell\notin C$. $\sigma$ makes some
literal of $C$ true, and it is not $-\ell$ (which is false), so it is still in $C\setminus\{-\ell\}$.

(b) Let $\sigma' = \sigma[\ell:=1]$ and take $C\in F$. If $\ell\in C$, then $\sigma'$ satisfies $C$.
Otherwise $C\setminus\{-\ell\}\in F|_\ell$ has a literal true under $\sigma$. That literal's variable is
not $\lvert\ell\rvert$, because $F|_\ell$ does not mention it, so it is also true under $\sigma'$. $\square$

**Lemma 5.2 (unit).** If $\{\ell\}\in F$, then $F$ is satisfiable iff $F|_\ell$ is.

*Proof.* Every model of $F$ satisfies the clause $\{\ell\}$, so it has $\sigma(\ell) = 1$, and Lemma 5.1(a) applies. The
converse is Lemma 5.1(b). $\square$

**Lemma 5.3 (pure literal).** If $-\ell$ occurs in no clause of $F$, then $F$ is satisfiable iff $F|_\ell$ is.
Moreover, $F|_\ell$ consists exactly of the clauses of $F$ that do not contain $\ell$.

*Proof.* The second statement holds because no clause contains $-\ell$. ($\Rightarrow$) If $\sigma\models F$,
let $\sigma' = \sigma[\ell := 1]$. Clauses containing $\ell$ are satisfied by $\sigma'$. Every other clause is satisfied
by some literal that is not $-\ell$ (since $-\ell$ never occurs), and $\sigma'$ only changes literals
over $\lvert\ell\rvert$, so the clause stays satisfied. Hence $\sigma'\models F$, and by 5.1(
a) $\sigma'\models F|_\ell$. ($\Leftarrow$) is Lemma 5.1(b). Several pure literals are handled one after another:
removing clauses never makes a pure literal impure. $\square$

**Lemma 5.4 (split).** For any literal $\ell$, $F$ is satisfiable iff $F|_\ell$ or $F|_{-\ell}$ is.

*Proof.* A model of $F$ makes either $\ell$ or $-\ell$ true. Apply Lemma 5.1(a) for that literal. The converse is Lemma
5.1(b). $\square$

## Theorems

**Theorem 5.5 (termination).** Every call of $\mathrm{search}$ terminates.

*Proof.* Use the measure $\mu(F) = \lvert\mathrm{var}(F)\rvert$. Every recursive call is on $F|_\ell$ for a
literal $\ell$ occurring in $F$: unit literals and split literals occur in $F$, and pure-literal elimination only
removes clauses. So $\mu(F|_\ell) < \mu(F)$. The propagation loop terminates for the same reason: each iteration
restricts by a unit literal and lowers $\mu$, and pure-literal elimination is a single pass.

A split literal always exists when step 4 is reached. After propagation $\emptyset \notin F$, the pure step only removes
clauses, and step 3 has excluded $F = \emptyset$. So $F$ is non-empty with non-empty clauses, and `chooseLiteral` is
total on such an $F$. Each call makes at most two recursive calls, and the measure is a natural number, so the recursion
tree has depth at most $n$ and at most $2^{n+1}$ nodes. $\square$

**Theorem 5.6 (soundness).** If $\mathrm{search}(\emptyset, F_0)$ returns $\alpha$, then every completion of $\alpha$
satisfies $F_0$.

*Proof.* For a clause $C$ and a partial assignment $\alpha$,
write $C^\alpha = C \setminus \{\ell \mid \alpha(\ell) = 0\}$ for the literals of $C$ that $\alpha$ does not make false.
Every state $(\alpha, F)$ that the algorithm works on satisfies:

- **(I1)** $\mathrm{var}(F) \cap \mathrm{dom}(\alpha) = \emptyset$;
- **(I2)** for every $C \in F_0$ that is not satisfied by $\alpha$: $C^\alpha \in F$.

*Initially* $\alpha = \emptyset$ and $F = F_0$, and $C^\emptyset = C$.

*Restriction* $(\alpha, F) \mapsto (\alpha[\ell], F|_\ell)$ for a literal $\ell$ occurring in $F$. (
I1): $\mathrm{var}(F|_\ell) \subseteq \mathrm{var}(F) \setminus \{\lvert\ell\rvert\}$
and $\mathrm{dom}(\alpha[\ell]) = \mathrm{dom}(\alpha) \cup \{\lvert\ell\rvert\}$. (I2): let $C$ not be satisfied
by $\alpha[\ell]$. Then it is not satisfied by $\alpha$ either, so $D = C^\alpha \in F$. Since $D \subseteq C$
and $\ell \notin C$, also $\ell \notin D$, so $D \setminus \{-\ell\} \in F|_\ell$. The only literal that becomes false
is $-\ell$, so $D \setminus \{-\ell\} = C^{\alpha[\ell]}$.

*Pure-literal step* for a pure literal $\ell$: $\alpha$ becomes $\alpha[\ell]$ and the clauses containing $\ell$ are
removed. (I1): the remaining clauses contain neither $\ell$ (those were removed) nor $-\ell$ (since $\ell$ is pure). (
I2): let $C$ not be satisfied by $\alpha[\ell]$. Then $C^\alpha \in F$ and $\ell \notin C^\alpha$, so $C^\alpha$ is not
removed. Since $-\ell$ does not occur in $F$, $-\ell \notin C^\alpha$, so $C^{\alpha[\ell]} = C^\alpha$, which is still
in the formula. Several pure literals are handled one after another.

*Split.* Both branches start from the same state $(\alpha, F)$ after propagation and the pure step, for which the
invariant holds, and each branch is a restriction. The second branch inherits nothing from a failed first branch.

When the algorithm returns, $F = \emptyset$. By (I2), a clause $C \in F_0$ not satisfied by $\alpha$ would
have $C^\alpha \in F = \emptyset$, which is impossible. So every clause of $F_0$ has a literal made true by $\alpha$. A
completion only adds values for unassigned variables, so it keeps these literals true. $\square$

**Theorem 5.7 (completeness).** If $F_0$ is satisfiable, $\mathrm{search}(\emptyset, F_0)$ returns a model.

*Proof.* We show by induction on $\mu(F)$ that $\mathrm{search}(\alpha, F)$ succeeds whenever $F$ is satisfiable. If $F$
is satisfiable, $\emptyset\notin F$. Unit propagation and pure-literal elimination keep satisfiability by Lemmas 5.2 and
5.3. If $F$ becomes empty, the call succeeds. Otherwise, by Lemma 5.4, one of $F|_\ell$, $F|_{-\ell}$ is satisfiable and
has a smaller measure. By the induction hypothesis the corresponding recursive call succeeds. The algorithm tries the
first branch and, if it fails, the second, so it succeeds. $\square$

Taken together, Theorems 5.5 to 5.7 say that DPLL is a decision procedure: it terminates, answers "satisfiable" exactly
for satisfiable inputs, and the model it returns is correct. Correctness does not depend on the branching heuristic. Any
literal occurring in $F$ works, which is why all four heuristics, with and without pure literals, must agree with brute
force. The test "agrees with brute force for every heuristic" checks this.

## Complexity

The search tree has at most $2^{n}$ leaves (Theorem 5.5). Each node costs $O(n\cdot\lvert F\rvert)$ for propagation,
which gives $O(2^n\cdot n\cdot\lvert F\rvert)$ in the worst case. The exponential is real. A DPLL run on an
unsatisfiable formula yields a tree-like resolution refutation whose size is at most the number of search-tree nodes
times $n + 1$, counting one resolution step per propagation step. Every resolution refutation of the pigeonhole formula
PHP(h+1, h) has size $2^{\Omega(h)}$ (Haken 1985), so DPLL needs exponentially many nodes on it. In the research report,
DPLL needed exactly $h!-1$ decisions on PHP(h+1, h) for all four heuristics; this was measured for $h \le 8$, not
proved.

## Brute force

There are two brute-force procedures. Both are correct by construction: they check the definition of satisfaction for
every assignment until one satisfies the input.

- `bruteForceCNF` works on an integer CNF. It tries the $2^n$ assignments as bit masks $0, 1, \dots, 2^n-1$, where
  variable $v$ corresponds to bit $n - v$, so variable 1 is the most significant bit. It returns the first mask that
  satisfies every clause. Tested by "returns models that satisfy the clauses" and by the agreement with DPLL.
- `bruteForceProp` works on a formula directly, without any CNF encoding. It enumerates `assignments (variables p)`: the
  assignments over the alphabetically sorted variables in binary counting order (false before true, the first variable
  most significant). It returns the first one under which the formula is true, so by construction its model is the first
  model in truth-table order, the same as `firstModel`. The test "on a formula agrees with the truth table" checks this.

The CLI uses `bruteForceProp` for `sat --solver brute` on a formula and `bruteForceCNF` on DIMACS input.
