# 01. Parsing and printing

**Theorem 1.1 (round trip).** For every formula $\varphi$ whose variable names are identifiers but not reserved words,
and for both
notations $N \in \{\text{Unicode}, \text{ASCII}\}$, $$\texttt{parseProp}(\texttt{pretty}_N(\varphi)) = \varphi.$$

Tested by: `LexerParserSpec`, "round-trips through the Unicode printer" and "… ASCII printer" (and the analogous
properties for predicate formulas).

## Definitions

**Levels.** Each binary operator $\circ$ has a level $\ell(\circ)$ and an associativity (`opInfo`):

| $\circ$       | $\leftrightarrow$ | $\to$ | $\vee$ | $\oplus$ | $\wedge$ |
|---------------|-------------------|-------|--------|----------|----------|
| $\ell(\circ)$ | 1                 | 2     | 3      | 4        | 5        |
| associativity | right             | right | left   | left     | left     |

Negation has level 6 and atoms (variables, constants) level 7. Write $\ell(\varphi)$ for the level of the root
of $\varphi$.

**Parsers.** For $k = 1, \dots, 5$ let $P_k$ be the parser of level $k$ (`iffLevel`, `impLevel`, `orLevel`, `xorLevel`,
`andLevel`). $P_6$ is `unary` and $P_7$ is `atom`. $P_0 = P_1$ is the formula parser. A left-associative level is
`chainl1 P_{k+1} op_k` and a right-associative one is `chainr1 P_{k+1} op_k`. $P_6$ parses `¬` followed by $P_6$,
or $P_7$. $P_7$ parses an identifier, a constant, or `(` $P_0$ `)`.

**Parser semantics.** `Logic.Parser.Core` is a deterministic backtracking parser: $p \mathbin{<|>} q$ returns the result
of $p$ if $p$ succeeds and otherwise runs $q$ on the same input. So "the parser returns $\varphi$ and leaves $u$" is
well-defined. The chains are
`chainl1 p op = p >>= rest` with `rest acc = (op, p, then rest) <|> pure acc`, and
`chainr1 p op = p`, then optionally `op` followed by `chainr1 p op` (that is, $P_q$ again).

**Printer.** `pretty` passes two arguments down: the parent operator $\pi$ (none at the root and below a negation) and a
context level $c$. Write $\mathrm{pr}_{\pi,c}(\varphi)$ for the string it produces:

- atoms are printed as themselves;
- $\mathrm{pr}_{\pi,c}(\neg\varphi) = \texttt{¬}\,\mathrm{pr}_{\text{none},6}(\varphi)$;
- for $\varphi = \psi \circ \chi$
  with $q = \ell(\circ)$: $s = \mathrm{pr}_{\circ,l}(\psi)\ \circ\ \mathrm{pr}_{\circ,r}(\chi)$
  where $(l, r) = (q, q+1)$ for left and $(q+1, q)$ for right associativity. The result is $(s)$ if $q < c$
  or $\mathrm{mixes}(\pi, \circ)$, and $s$ otherwise. Here $\mathrm{mixes}(\pi, \circ)$ holds when $\pi$ and $\circ$ are
  two *different* operators from $\{\wedge, \vee, \oplus\}$ (`mixesJunctions`).

Only binary nodes are ever parenthesised, and the string $s$ itself does not depend on $\pi$ or $c$. Call $s$ the *bare*
form of $\varphi$; it equals $\mathrm{pr}_{\text{none},0}(\varphi)$, because $q < 0$ is false
and $\mathrm{mixes}(\text{none}, \circ)$ is false. The printer only uses context levels $0 \le c \le 6$. Each
level $1, \dots, 5$ belongs to exactly one operator.

**Followers.** A token $t$ is a *follower at level $c$* if $t$ is the end of the input, `)`, or a binary
operator $\circ$ with $\ell(\circ) < c$. A follower at level $c$ is a follower at every level $c' \ge c$.

## Lexical lemma

**Lemma 1.2.** Lexing $\mathrm{pr}_{\pi,c}(\varphi)$ gives exactly the tokens the printer intended: the identifiers,
constant symbols, operators and parentheses, in order.

*Proof.* The printer separates binary operators by spaces from their operands. The only adjacent tokens without a space
are: a negation sign followed by the start of a formula (`¬`, `!`, an identifier, a constant or `(`), and parentheses
next to formula text. We check that maximal munch never merges such a pair.

- `¬` and `⊤`, `⊥` are not identifier characters.
- In ASCII, `!` could only merge into `!=`, but a formula never starts with `=`.
- An identifier ends at the first character that is not a letter, digit, `_` or `'`. Every printed symbol that follows
  an identifier is a space or `)`.
- Variable names are not reserved words, so each lexes as an identifier and not as a keyword.

The ASCII operators `&`, `|`, `^`, `->` and `<->` are surrounded by spaces, so they lex as themselves. $\square$

## Main lemma

**Lemma 1.3.** For every formula $\varphi$, every parent $\pi$, every $c \in \{0, \dots, 6\}$ and every token
sequence $u$ that starts with a follower at level $c$: the parser $P_c$, applied to the tokens
of $\mathrm{pr}_{\pi,c}(\varphi)$ followed by $u$, returns $\varphi$ and leaves exactly $u$.

*Proof.* Induction on the size of $\varphi$. Within the induction step for $\varphi$ we first prove the cases where the
printed form is not parenthesised, using the induction hypothesis only on proper subformulas. Then we prove the
parenthesised case, which uses the unparenthesised case for the same $\varphi$ (already established) and nothing else.

A remark used in every case: $P_c$ for $c \le 5$ first calls $P_{c+1}$, and so on down to the level where the formula's
root is read. When a chain level $k$ gets back control, it continues only if the next token is the operator of
level $k$. If the next token is a follower at level $c \le k$, it is not an operator of level $k$, so every level from
the inner one back up to $c$ stops and passes the remaining input on unchanged. We call this *unwinding*.

*Atoms.* $P_c$ descends to $P_6$, which does not see `¬` and runs $P_7$. $P_7$ reads the single identifier or constant
token. Then the levels unwind.

*Negation* $\neg\psi$, printed as `¬` $\mathrm{pr}_{\text{none},6}(\psi)$ (never parenthesised). $P_c$ descends
to $P_6$, which consumes `¬` and runs $P_6$ on $\mathrm{pr}_{\text{none},6}(\psi)\,u$. The first token of $u$ is a
follower at level $c \le 6$, hence at level 6. By the induction hypothesis on $\psi$ (with $\pi = $ none, $c = 6$), this
returns $\psi$ and leaves $u$. Then the levels unwind.

*Binary, right-associative, unparenthesised:* $\varphi = \psi \circ \chi$, $q = \ell(\circ)$, printed
as $\mathrm{pr}_{\circ,q+1}(\psi)\ \circ\ \mathrm{pr}_{\circ,q}(\chi)$. Not being parenthesised means $q \ge c$,
so $P_c$ descends to $P_q$ = `chainr1` $P_{q+1}$ $\circ$.

1. $P_{q+1}$ runs on $\mathrm{pr}_{\circ,q+1}(\psi)\ \circ \dots$. The token $\circ$ has level $q < q+1$, so it is a
   follower at level $q+1$. By the induction hypothesis on $\psi$, $P_{q+1}$ returns $\psi$ and
   leaves $\circ\,\mathrm{pr}_{\circ,q}(\chi)\,u$.
2. `chainr1` consumes $\circ$ and runs $P_q$ on $\mathrm{pr}_{\circ,q}(\chi)\,u$. The first token of $u$ is a follower
   at level $c \le q$, hence at level $q$. By the induction hypothesis on $\chi$, this returns $\chi$ and leaves $u$.
3. $P_q$ returns $\psi \circ \chi$, and the levels from $q - 1$ to $c$ unwind.

*Binary, left-associative, unparenthesised.* Let $\circ$ be left-associative with level $q \ge c$. Write $\varphi$ along
its left spine as $\varphi = (\dots((a_1 \circ a_2) \circ a_3) \dots) \circ a_m$ with $m \ge 2$, where the root of $a_1$
is not $\circ$.

*Claim (left
chains).* $\mathrm{pr}_{\pi,c}(\varphi) = \mathrm{pr}_{\circ,q+1}(a_1)\ \circ\ \mathrm{pr}_{\circ,q+1}(a_2)\ \circ \dots \circ\ \mathrm{pr}_{\circ,q+1}(a_m)$.

The left child of a $\circ$-node on the spine (other than $a_1$) is again a $\circ$-node printed with parent $\circ$ in
context $q$. It gets no parentheses: $q < q$ is false and $\mathrm{mixes}(\circ, \circ)$ is false. So the spine prints
flat. Every $a_j$ with $j \ge 2$ is a right child, printed as $\mathrm{pr}_{\circ,q+1}(a_j)$. The leftmost operand is
printed as $\mathrm{pr}_{\circ,q}(a_1)$. This equals $\mathrm{pr}_{\circ,q+1}(a_1)$: the two can only differ if $a_1$ is
a binary node of level exactly $q$, and the only operator of level $q$ is $\circ$, which the root of $a_1$ is not.

*Loop invariant of `chainl1`.* After the loop has read $j$ operands ($1 \le j \le m$), the accumulator
is $(\dots(a_1 \circ a_2) \dots) \circ a_j$ and the remaining input
is $\circ\ \mathrm{pr}_{\circ,q+1}(a_{j+1}) \dots u$ (or just $u$ when $j = m$).

- *Start.* $P_q$ runs $P_{q+1}$ on $\mathrm{pr}_{\circ,q+1}(a_1)$ followed by $\circ$ (if $m \ge 2$, always). $\circ$ is
  a follower at level $q+1$, and $a_1$ is a proper subformula of $\varphi$. By the induction hypothesis, $P_{q+1}$
  returns $a_1$ and leaves $\circ \dots$.
- *Step.* If $j < m$, `rest` sees $\circ$, consumes it, and runs $P_{q+1}$ on $\mathrm{pr}_{\circ,q+1}(a_{j+1})$
  followed by either $\circ$ (if $j + 1 < m$) or $u$. In both cases the next token is a follower at level $q+1$: $\circ$
  has level $q$, and the first token of $u$ is a follower at level $c \le q$. By the induction hypothesis on the proper
  subformula $a_{j+1}$, it returns $a_{j+1}$. The accumulator becomes $(\dots) \circ a_{j+1}$.
- *Exit.* When $j = m$, the next token is the first token of $u$, a follower at level $c \le q$. It is not $\circ$, so
  `rest` takes `pure acc` and returns $\varphi$ with $u$ remaining.

Then the levels from $q - 1$ to $c$ unwind.

*Parenthesised.* The printed form is $(s)$, where $s$ is the bare form $\mathrm{pr}_{\text{none},0}(\varphi)$ of a
binary $\varphi$. $P_c$ descends to $P_6$, which does not see `¬` and runs $P_7$. $P_7$ fails on the identifier and
constant alternatives and takes `(` $P_0$ `)`. $P_0$ runs on $\mathrm{pr}_{\text{none},0}(\varphi)$ followed by `)` $u$.
The token `)` is a follower at level 0, and $\mathrm{pr}_{\text{none},0}(\varphi)$ is not parenthesised, so the
unparenthesised cases above (already proved for this $\varphi$) give: $P_0$ returns $\varphi$ and leaves `)` $u$. $P_7$
consumes `)`, and the levels from 6 to $c$ unwind on $u$. $\square$

*Proof of Theorem 1.1.* Apply Lemma 1.2, then Lemma 1.3 with $\pi = $ none, $c = 0$ and $u$ = end of input (`pretty`
starts with exactly these arguments). The final `eof` succeeds. $\square$

## Predicate formulas (proof sketch)

This section is a sketch, not a full proof. The round trip for predicate formulas is checked by the QuickCheck
properties named above (300 generated formulas per notation), and the sketch explains why it holds. The predicate
printer extends the scheme above as follows.

- **Terms** use levels 1 (`+`, `-`, left-associative), 2 (`*`, left-associative) and 3 (unary minus), with the same flat
  left chains and parenthesisation rule ($q < c$); Lemma 1.3's argument applies to them with these three levels. Integer
  literals are non-negative in the syntax tree (a negative number is `TNeg`), so `-3` round-trips as `TNeg (TNum 3)`.
- **Lexing terms.** Unary minus is printed directly before its operand (`-x`, `-3`, `-(x + 1)`, `--3`). The lexer reads
  `-` as a single token unless it starts `->`, and a term never starts with `>`. Binary minus is printed with spaces (
  `x - -3`). Domains are printed as `{-3..5}` or `{1, 2}`; the lexer reads `..` as one token only when two dots are
  adjacent, and a quantifier header is printed as `∀x. ` with a space after the single dot, so `x.` never merges into
  `..`.
- **Negated comparisons** are printed as `¬(a = b)` (`Pred/Pretty.hs`). Without the parentheses, `¬a = b` would read
  back as a negated term on the left of a comparison. The parser reads `¬` followed by `(`, then tries a parenthesised
  formula; the comparison inside parses as a formula.
- **Quantifiers** have the lowest precedence because their body extends as far to the right as possible. The printer
  passes a flag *open*: whether the current subformula may extend to the end of its enclosing text. The root and every
  parenthesised body are open; the left operand of a binary operator is not; the right operand is open exactly when its
  parent is open or parenthesised; a negation passes the flag on. A quantifier is printed without parentheses only when
  it is open. So the body parser $P_0$ of an unparenthesised quantifier always stops at `)` or the end of the input,
  both followers at level 0, and the case analysis of Lemma 1.3 goes through with one extra case for quantifiers.
- **Domains** are normalised (sorted, without duplicates) by the parser, and the generators produce normalised domains,
  so the printed domain reads back to the same list.

## Error positions

`Logic.Parser.Core` reports the failure with the greatest position. All alternatives that failed at that position
contribute their expected items. A successful branch carries its furthest failure as a hint (Parsec-style). So when a
later `eof` check fails at position $p$, while an abandoned alternative had progressed to $p' > p$, the message
reports $p'$. Example: in `A & (B |` the parser reaches the end of the input inside the parentheses and reports column
9, "expected a formula". This is a property of the error *message*, not of the parse result, and the unit tests check
it.
