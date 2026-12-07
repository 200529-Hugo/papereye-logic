# Start here

A short tour of the project for readers who have not worked with formal logic or SAT solvers. Every example below is
real output of the command-line tool. The other documents give the precise definitions; this page only shows how the
parts fit together.

## Formulas and truth tables

A propositional formula combines variables such as `A` and `B`, each true or false, with logical operators. Every
operator has an ASCII and a Unicode spelling:

| ASCII     | Unicode | Meaning                                |
|-----------|---------|----------------------------------------|
| `!A`      | `¬A`    | not A                                  |
| `A & B`   | `A ∧ B` | A and B                                |
| `A \| B`  | `A ∨ B` | A or B, or both                        |
| `A ^ B`   | `A ⊕ B` | exactly one of A and B                 |
| `A -> B`  | `A → B` | if A then B (true whenever A is false) |
| `A <-> B` | `A ↔ B` | A and B have the same value            |

An assignment gives every variable a value. A truth table lists all assignments:

```
$ papereye-logic table "A & B"
A │ B │ A ∧ B
──┼───┼──────
0 │ 0 │ 0
0 │ 1 │ 0
1 │ 0 │ 0
1 │ 1 │ 1

True in 1 of 4 rows.
```

A formula is *satisfiable* if at least one row is true, a *tautology* if every row is true and a *contradiction* if no
row is. The table answers all three questions, but it has $2^n$ rows for $n$ variables: 30 variables already give more
than a billion. Most of the project is about doing better than that, and about showing that the faster methods give the
same answers.

## Parsing

The input is first split into tokens by a lexer and then turned into a syntax tree by a parser. The parser is built on a
small parser-combinator library in `Logic.Parser.Core`; there is no parser generator. Operator precedence decides the
shape of the tree when there are no parentheses: `¬` binds tightest, then `∧`, `⊕`, `∨`, `→` and `↔`.

```
$ papereye-logic parse --tree "A & (B | !B)"
Formula: A ∧ (B ∨ ¬B)
Kind: propositional
Variables: A, B
Size: 6 nodes, depth 4

∧
├── A
└── ∨
    ├── B
    └── ¬
        └── B
```

Errors point at the position where parsing failed:

```
$ papereye-logic analyze "A & (B |"
Error: line 1, column 9: unexpected end of input, expected a formula
  A & (B |
          ^
```

The printer and the parser share one operator table, which is what makes it possible to prove that printing a tree and
parsing the result gives back the same tree ([proof 01](proofs/01-parsing.md)).

## Simplification and normal forms

The simplifier applies rewrite rules. Each rule preserves the meaning of the formula and makes it strictly smaller, so
simplification always terminates ([proof 03](proofs/03-simplification.md)):

```
$ papereye-logic simplify --steps "A & (B | !B)"
Expression: A ∧ (B ∨ ¬B)
  1. complement: B ∨ ¬B becomes ⊤
     A ∧ ⊤
  2. identity: A ∧ ⊤ becomes A
     A
Simplified: A
```

SAT solvers work on *conjunctive normal form* (CNF): a conjunction of clauses, where each clause is a disjunction of
variables and negated variables. Converting by distribution gives an equivalent formula, but for some formulas the
result is necessarily exponential in size ([proof 02](proofs/02-normal-forms.md)). The Tseitin translation avoids this
by introducing auxiliary variables. Its output is only *equisatisfiable* with the input (satisfiable exactly when the
input is), which is all a SAT solver needs:

```
$ papereye-logic cnf "(a1 & b1) | (a2 & b2)"
Expression: (a1 ∧ b1) ∨ (a2 ∧ b2)
CNF: (a1 ∨ a2) ∧ (a1 ∨ b2) ∧ (a2 ∨ b1) ∧ (b1 ∨ b2)
Clauses: 4
```

For this family of formulas with $k$ pairs, distribution produces $2^k$ clauses and Tseitin $6k - 2$.

## SAT solving

The project has two solvers. Brute force tries every assignment. DPLL searches more cleverly:

1. **Unit propagation.** A clause with one remaining literal forces that literal's value.
2. **Pure literals** (optional). A variable that occurs with only one sign can be set to make all those occurrences
   true.
3. **Branching.** Otherwise, pick a variable with a heuristic, try one value and, if that leads to an empty clause,
   backtrack and try the other.

```
$ papereye-logic sat "(A | B) & !A"
Expression: (A ∨ B) ∧ ¬A
Solver: DPLL (heuristic: moms), Tseitin CNF
Result: SATISFIABLE
Model:
  A = False
  B = True
```

There are four branching heuristics. The [research report](research/report.md) compares them,
and [proof 05](proofs/05-dpll.md) shows that DPLL is correct whichever one is used.

## Predicate logic over finite models

Predicate logic adds quantifiers (`forall`, `exists`) and predicates such as `Even(x)`. In general such formulas cannot
be decided by enumeration, so this project only evaluates them inside a finite model that you describe in a `.logic`
file:

```
domain = {1, 2, 3, 4, 5}

predicate Even = {2, 4}
predicate Odd = {1, 3, 5}

formula = forall x. Even(x) -> !Odd(x)
```

```
$ papereye-logic evaluate examples/even-odd.logic
Domain size: 5
Formula: ∀x. Even(x) → ¬Odd(x)
Result: True
```

A true existential statement comes with a witness, and a false universal one with a counterexample:

```
$ papereye-logic evaluate "exists x in {1..10}. x * x = 49"
Formula: ∃x ∈ {1..10}. x * x = 49
Result: True
Witness: x = 7
```

Models are validated before evaluation (unknown predicates, wrong arities, recursive definitions), so evaluation itself
cannot fail or loop ([proof 06](proofs/06-predicate-evaluation.md)).

## How correctness is checked

- **Example and golden tests** fix the exact output for known inputs, including every example on this page.
- **Property tests** (QuickCheck) generate random formulas, clause sets and models, and compare each algorithm with a
  slow reference that decides everything by enumerating assignments. Failing cases are shrunk to a minimal example.
- **Paper proofs** in [proofs/](proofs/README.md) cover the parser, the normal forms, the simplifier, Tseitin, DPLL and
  predicate evaluation. Each main theorem has a matching property test.

## What the experiments show

The [research report](research/report.md) runs all solvers on the same seeded instances:

- DPLL is about 18 times faster than brute force at 15 variables and about 290 times at 20, and the gap keeps growing.
- Random 3-SAT is hardest around 4.5 clauses per variable on the grid that was measured (steps of 0.5), close to the
  known threshold estimate of about 4.26.
- On pigeonhole formulas (9 pigeons, 8 holes) every heuristic needs the same factorial number of decisions. This fits
  the known exponential lower bound for resolution proofs of these formulas.

## Where to go next

| Topic                               | Document                                 |
|-------------------------------------|------------------------------------------|
| Input syntax and model files        | [language.md](language.md)               |
| All commands and options            | [cli.md](cli.md)                         |
| Module structure and design choices | [architecture.md](architecture.md)       |
| Running time of each operation      | [algorithms.md](algorithms.md)           |
| Test suite                          | [testing.md](testing.md)                 |
| Proofs                              | [proofs/README.md](proofs/README.md)     |
| Experiments                         | [research/report.md](research/report.md) |
