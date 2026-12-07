# 03. Simplification

The simplifier rewrites subformulas with the rules below until none applies. In the table, $a$ and $b$ are arbitrary
formulas and every rule has a symmetric variant where it makes sense (both $a\wedge\top$ and $\top\wedge a$, for
example). "Size change" is $\lvert\text{right}\rvert - \lvert\text{left}\rvert$.

| Rule (`Rule`)               | Left                                                       | Right                         | Size change                          |
|-----------------------------|------------------------------------------------------------|-------------------------------|--------------------------------------|
| constant negation           | $\neg\top$, $\neg\bot$                                     | $\bot$, $\top$                | $-1$                                 |
| double negation             | $\neg\neg a$                                               | $a$                           | $-2$                                 |
| identity                    | $a\wedge\top$, $a\vee\bot$                                 | $a$                           | $-2$                                 |
| annihilation                | $a\wedge\bot$, $a\vee\top$                                 | $\bot$, $\top$                | $-(1+\lvert a\rvert)$                |
| idempotence                 | $a\wedge a$, $a\vee a$                                     | $a$                           | $-(1+\lvert a\rvert)$                |
| complement                  | $a\wedge\neg a$, $a\vee\neg a$                             | $\bot$, $\top$                | $-(1+2\lvert a\rvert)$               |
| absorption                  | $a\wedge(a\vee b)$, $a\vee(a\wedge b)$ (any operand order) | $a$                           | $-(2+\lvert a\rvert+\lvert b\rvert)$ |
| xor with constant           | $a\oplus\bot$, $a\oplus\top$                               | $a$, $\neg a$                 | $-2$, $-1$                           |
| xor with itself             | $a\oplus a$, $a\oplus\neg a$                               | $\bot$, $\top$                | $\le -2$                             |
| implication with constant   | $\top\to a$, $\bot\to a$, $a\to\top$, $a\to\bot$           | $a$, $\top$, $\top$, $\neg a$ | $\le -1$                             |
| implication with itself     | $a\to a$, $a\to\neg a$, $\neg a\to a$                      | $\top$, $\neg a$, $a$         | $\le -2$                             |
| biconditional with constant | $a\leftrightarrow\top$, $a\leftrightarrow\bot$             | $a$, $\neg a$                 | $-2$, $-1$                           |
| biconditional with itself   | $a\leftrightarrow a$, $a\leftrightarrow\neg a$             | $\top$, $\bot$                | $\le -2$                             |

## Soundness

**Lemma 3.1.** Each rule is an equivalence: left $\equiv$ right.

*Proof.* Each right-hand side depends on at most the values of $a$ and $b$. By compositionality it suffices to compare
left and right for all combinations of these values, at most four rows per rule. Examples:

- complement: $[\![a\vee\neg a]\!] = \max(v, 1-v) = 1$;
- absorption: $\min(v, \max(v, w)) = v$;
- $a\to\neg a$: $\max(1-v, 1-v) = 1 - v$;
- $a\oplus\top$: $(v \ne 1) = 1-v$.

The remaining rows are equally direct. The test "every rule application is sound" checks every rewrite performed on
random formulas against the truth table. $\square$

**Theorem 3.2 (soundness).** $\mathtt{simplify}(\varphi) \equiv \varphi$, and every intermediate formula of
`simplifySteps` is equivalent to $\varphi$.

*Proof.* A step replaces a subformula $s$ by $s'$, with $s\equiv s'$ by Lemma 3.1, inside a context $C$. By Lemma
0.4, $C[s]\equiv C[s']$. The claim follows by induction on the number of steps, and equivalence is transitive.

For `simplify`, use structural induction on $\varphi$. `simplify` replaces the children by their simplified forms, which
are equivalent to them by the induction hypothesis, so the node stays equivalent by Lemma 0.4. It then applies `root`
repeatedly at the root. Each application is an equivalence by Lemma 3.1, and the loop terminates because each
application lowers the size (Lemma 3.3). $\square$

## Termination

**Lemma 3.3.** Every rule strictly decreases the size. Consequently every rewrite step $C[s] \to C[s']$ does
too: $\lvert C[s']\rvert - \lvert C[s]\rvert = \lvert s'\rvert - \lvert s\rvert < 0$.

*Proof.* By the last column of the table, where $\lvert a\rvert, \lvert b\rvert \ge 1$. The size of $C[s]$ is the size
of the context plus $\lvert s\rvert$. $\square$

**Theorem 3.4 (termination).** `simplifySteps` performs at most $\lvert\varphi\rvert - 1$ rewrites.

*Proof.* The sizes along the sequence form a strictly decreasing sequence of positive integers starting
at $\lvert\varphi\rvert$, so it has at most $\lvert\varphi\rvert$ elements and at most $\lvert\varphi\rvert - 1$
steps. $\square$

This is the standard termination argument by a measure into the well-founded order $(\mathbb{N}, <)$. Tested by "every
step strictly decreases the size" and "terminates within |φ| steps".

## The one-pass simplifier reaches a normal form

A formula is **simplified** (in normal form) if no rule applies to any of its subformulas (`isSimplified`).

**Theorem 3.5.** $\mathtt{simplify}(\varphi)$ is simplified.

*Proof.* Structural induction. For a binary node, `simplify` first simplifies both children, which by the induction
hypothesis are then simplified. It then calls `root` on $q = a' \circ b'$. Inspecting the rules shows that whenever a
rule fires at the root of $q$, the result is one of:

1. a subformula of $a'$ or $b'$ (a child, or a grandchild when double negation fires below a negation), which is
   simplified, because every subformula of a simplified formula is simplified;
2. a constant, which is simplified;
3. $\neg a'$ with $a'$ simplified.

So `root` maintains the loop invariant *all proper subformulas of the current formula are simplified*. Only case 3 can
leave a redex, and only at the root ($\neg\neg c$ or $\neg$ of a constant), so `root` is applied again. The loop
terminates by Lemma 3.3, and on exit no rule applies at the root while, by the invariant, all proper subformulas are
simplified. The negation case is the same with one child. $\square$

Remark: the one-pass result coincides with the final formula of the step-by-step trace, which rewrites the first redex
in post-order. This is tested ("the one-pass simplifier equals the step-by-step result") but not proved here. Both are
sound and terminating independently, by Theorems 3.2 and 3.4.

## What the simplifier does not do

The normal form is not unique up to equivalence and not minimal. $(A\wedge B)\vee(A\wedge\neg B)$ is simplified,
although it is equivalent to $A$. Finding a smallest equivalent formula is a much harder problem (it is coNP-hard, since
deciding whether a formula is equivalent to $\top$ is a special case, and Buchfuhrer and Umans showed that the
minimum-equivalent-expression problem is $\Sigma_2^p$-complete under Turing reductions; completeness under many-one
reductions is open). Reference: D. Buchfuhrer and C. Umans, "The complexity of Boolean formula minimization", *Journal
of Computer and System Sciences* 77(1), 2011 (conference version ICALP 2008). The simplifier is a fast, provably safe
clean-up, not a minimiser.
