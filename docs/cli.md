# Command-line reference

```
papereye-logic <command> [arguments] [options]
```

Global options: `--ascii` (ASCII instead of Unicode output), `--help`, `--version`.

Exit codes: `0` success, `1` invalid input (syntax error, invalid model, unreadable file), `2` usage error (unknown
command or option, wrong number of arguments). Errors go to standard error.

Quote expressions in the shell: `papereye-logic analyze "A & (B | !B)"`.

## Propositional logic

### `analyze EXPR`

Summary of a formula: normalised form, variables, simplified form, satisfiability, tautology and contradiction, and one
satisfying and one falsifying assignment where they exist.

```
$ papereye-logic analyze "A & (B | !B)"
Expression: A ∧ (B ∨ ¬B)
Variables: A, B
Simplified: A

Satisfiable: Yes
Tautology: No
Contradiction: No

Satisfying assignment:
  A = True
  B = False

Falsifying assignment:
  A = False
  B = False
```

Formulas with at most 20 variables are decided by enumerating the truth table, so the reported assignments are the first
ones in truth-table order (false before true, variables in alphabetical order). Larger formulas are decided with DPLL on
the Tseitin CNF.

### `parse EXPR [--tree]`

Validates a propositional or predicate formula and prints it with facts about its structure. `--tree` draws the syntax
tree.

```
$ papereye-logic parse --tree "A -> B & C"
Formula: A → B ∧ C
Kind: propositional
Variables: A, B, C
Size: 5 nodes, depth 3

→
├── A
└── ∧
    ├── B
    └── C
```

### `evaluate EXPR [VAR=VALUE ...]`

Evaluates a propositional formula under an assignment. Values: `1`, `0`, `true`, `false`, `t`, `f`. Every variable needs
exactly one value: a missing value is an input error (exit 1), and a variable assigned twice or one that does not occur
in the formula is a usage error (exit 2).

```
$ papereye-logic evaluate "A & B" A=1 B=0
Expression: A ∧ B
Assignment: A = True, B = False
Result: False
```

### `table EXPR [--max-vars N]`

The truth table, rows in binary counting order. Refuses formulas with more than 16 variables unless `--max-vars` is
raised.

```
$ papereye-logic table "A -> B"
A │ B │ A → B
──┼───┼──────
0 │ 0 │ 1
0 │ 1 │ 1
1 │ 0 │ 0
1 │ 1 │ 1

True in 3 of 4 rows.
```

### `equiv EXPR1 EXPR2`

Decides logical equivalence over the union of both variable sets. When the formulas differ, it prints an assignment that
distinguishes them.

```
$ papereye-logic equiv "A -> B" "B -> A"
Left: A → B
Right: B → A
Equivalent: No

Counterexample:
  A = False
  B = True
  left is True, right is False
```

### `simplify EXPR [--steps]`

Simplifies with terminating rewrite rules ([rule list and proofs](proofs/03-simplification.md)). `--steps` shows every
rewrite.

```
$ papereye-logic simplify --steps "A & (B | !B)"
Expression: A ∧ (B ∨ ¬B)
  1. complement: B ∨ ¬B becomes ⊤
     A ∧ ⊤
  2. identity: A ∧ ⊤ becomes A
     A
Simplified: A
```

### `nnf EXPR`, `cnf EXPR`, `dnf EXPR`

Negation, conjunctive and disjunctive normal form.

- `cnf` distributes `∨` over `∧`. The result is equivalent to the input but can be exponentially larger.
- `cnf --tseitin` gives the linear-size Tseitin CNF, which is equisatisfiable with the input but not equivalent to it.
  It introduces auxiliary variables `τ1, τ2, …`.
- `cnf --dimacs` (combinable with `--tseitin`) prints DIMACS, with comment lines that map variable numbers to names.

```
$ papereye-logic cnf "(a1 & b1) | (a2 & b2)"
Expression: (a1 ∧ b1) ∨ (a2 ∧ b2)
CNF: (a1 ∨ a2) ∧ (a1 ∨ b2) ∧ (a2 ∨ b1) ∧ (b1 ∨ b2)
Clauses: 4
```

### `sat EXPR` and `sat --dimacs FILE`

Decides satisfiability.

| Option                                     | Meaning                                                                                        |
|--------------------------------------------|------------------------------------------------------------------------------------------------|
| `--solver brute\|dpll`                     | Brute force (on a formula: its truth table; on DIMACS: all 2^n assignments) or DPLL (default). |
| `--heuristic first\|occurrences\|moms\|jw` | DPLL branching heuristic (default `moms`).                                                     |
| `--no-pure`                                | Disable the pure-literal rule.                                                                 |
| `--naive-cnf`                              | Give DPLL the distribution CNF instead of the Tseitin CNF.                                     |
| `--stats`                                  | Decisions, propagations, pure literals, conflicts (or assignments checked) and time.           |

```
$ papereye-logic sat --stats "(A | B) & (!A | B) & (A | !B) & (!A | !B)"
Expression: (A ∨ B) ∧ (¬A ∨ B) ∧ (A ∨ ¬B) ∧ (¬A ∨ ¬B)
Solver: DPLL (heuristic: moms), Tseitin CNF
Result: UNSATISFIABLE

Statistics:
  decisions: 1
  propagations: 9
  pure literals: 0
  conflicts: 2
  time: 0.220 ms
```

On DIMACS input the model is printed as signed variable numbers (`Model: 1 2 -3`).

Brute force refuses inputs with more than 30 variables (2^30 assignments) and suggests `--solver dpll`. On a formula the
count is that of the formula's own variables; on DIMACS input it is the header's variable count.

The DIMACS reader is strict. Comment lines must start with `c`; a comment after literals on the same line is an error. A
clause ends with `0` (`-0` counts as `0`) and may span several lines; a last clause without a final `0` is accepted. A
line starting with `%` ends the clause section. The header's numbers must be below 2^62, every literal must be within
the declared variable count, and the number of clauses must match the header.

## Predicate logic

### `evaluate FILE.logic`

Evaluates every `formula` of a [model file](language.md#model-files-logic).

How `evaluate` reads its argument: an argument ending in `.logic` is always a model file. Otherwise it is parsed as a
propositional formula, then as a predicate formula. Only if both parses fail and no assignments follow is an existing
file with that name read as a model file. So `evaluate examples` evaluates the formula `examples` (and reports that it
has no value), even though a directory with that name exists. For a false `∀` it prints the first counterexample, for a
true `∃` the first witness (following nested quantifiers of the same kind).

```
$ papereye-logic evaluate examples/even-odd.logic
Domain size: 5
Formula: ∀x. Even(x) → ¬Odd(x)
Result: True
```

### `evaluate "CLOSED FORMULA"`

A predicate formula on the command line, with explicit domains on its quantifiers. Assignments are not allowed here: the
formula must be closed.

```
$ papereye-logic evaluate "forall x in {1..5}. x * x < 10"
Formula: ∀x ∈ {1..5}. x * x < 10
Result: False
Counterexample: x = 4
```

## Experiments

### `bench EXPERIMENT [options]`

Runs a solver experiment and writes CSV to standard output. Instances come from a seeded generator, so a rerun with the
same options solves the same instances. Only the time columns vary.

| Experiment   | What it measures                                                                          |
|--------------|-------------------------------------------------------------------------------------------|
| `ratio`      | Random 3-SAT with `--vars` variables, clause/variable ratio 1.0 to 8.0 in steps of 0.5.   |
| `scaling`    | Random 3-SAT at ratio 4.26, 5 to `--max-vars` variables in steps of 5.                    |
| `pigeonhole` | PHP(h+1, h) for h = 1 to `--max-holes`.                                                   |
| `cnf-size`   | Distribution CNF versus Tseitin CNF on (a1 ∧ b1) ∨ … ∨ (ak ∧ bk), k = 1 to `--max-pairs`. |

| Option                                             | Default                                               |
|----------------------------------------------------|-------------------------------------------------------|
| `--seed N`                                         | 2026                                                  |
| `--instances N` (random instances per point)       | 20                                                    |
| `--repeats N` (timing repetitions, pigeonhole)     | 3                                                     |
| `--vars N` (ratio experiment)                      | 16                                                    |
| `--max-vars N` (scaling experiment)                | 60                                                    |
| `--brute-max-vars N` (skip brute force above this) | 20                                                    |
| `--max-holes N`                                    | 7                                                     |
| `--max-pairs N`                                    | 12                                                    |
| `--solvers LIST`                                   | `brute,dpll-first,dpll-occurrences,dpll-moms,dpll-jw` |

Solver names are `brute`, `dpll` (the default configuration), `dpll-<heuristic>` and `dpll-<heuristic>-nopure`.

Numeric options take a whole number from 0 to 10^9 (`--seed` takes any 64-bit unsigned value). The ratio experiment
needs `--vars` of at least 3, since every clause has three distinct variables. Invalid values are usage errors (exit 2).

`bench/run-all.sh` regenerates all data used in the [research report](research/report.md).
