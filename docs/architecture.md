# Architecture

PaperEye Logic is one Cabal package with a library, a thin executable and a test suite. The library depends only on
`base` and `containers`. The parser, the logic engine and the SAT solvers are all written from scratch. The tests also
use `hspec` and `QuickCheck`.

```
app/Main.hs                 calls Logic.CLI.main'
src/Logic/
  Lexer.hs                  tokens with positions, ASCII and Unicode spellings
  Parser/Core.hs            parser combinators: backtracking, furthest-failure errors
  Prop/
    Syntax.hs               Prop AST, variables, size, depth
    Parser.hs               propositional grammar (precedence climbing by levels)
    Pretty.hs               printer, syntax trees, shared operator table
    Eval.hs                 assignments, evaluation, enumeration order
    TruthTable.hs           truth tables and their rendering
    Semantics.hs            models, tautology, contradiction, equivalence
    Simplify.hs             terminating rewrite rules, step traces
    NormalForm.hs           NNF, CNF and DNF by distribution, shape predicates
    Tseitin.hs              linear equisatisfiable CNF
  SAT/
    CNF.hs                  integer CNF, encoding, models, statistics
    BruteForce.hs           enumeration on CNF and on formulas
    DPLL.hs                 DPLL with four heuristics, optional pure literals
    Dimacs.hs               DIMACS reader and writer
    Generate.hs             random k-SAT, pigeonhole, CNF blow-up family
  Pred/
    Syntax.hs               terms, formulas, quantifiers, finite domains
    Parser.hs               predicate grammar, terms, domains
    Pretty.hs               printer and syntax trees
    Model.hs                .logic files, model validation
    Eval.hs                 evaluation, witnesses and counterexamples
  Random.hs                 SplitMix64 for reproducible instances
  Bench.hs                  experiments with CSV output
  CLI.hs                    argument handling and all commands
test/                       Hspec specs and QuickCheck properties
examples/                   model files and DIMACS files
bench/run-all.sh            regenerates the research data
docs/                       language, CLI, algorithms, proofs, research report
```

## Pipeline

```
text ─► Lexer ─► tokens ─► Parser ─► AST ─┬─► Eval / TruthTable / Semantics
                                          ├─► Simplify
                                          ├─► NormalForm ─► clauses ─┐
                                          ├─► Tseitin ───► clauses ──┼─► CNF encoding ─► BruteForce / DPLL
                                          │                 DIMACS ──┘
                                          └─► Pred.Model ─► validation ─► Pred.Eval
```

## Design decisions

- **One lexer for all inputs.** Propositional formulas, predicate formulas and model files share the tokens, so every
  operator has the same ASCII and Unicode spellings everywhere.
- **A small self-written parser-combinator core.** `Logic.Parser.Core` has full backtracking and reports the error that
  got furthest into the input, merging the expected items of alternatives that failed at the same place. Successful
  branches carry the furthest failure as a hint, so an error after a backtracked alternative still points at the deepest
  position the parser reached. Semantic errors raised after a successful parse (`failAt`) take priority over syntactic
  hints.
- **One operator table.** The parsers and printers share precedence and associativity (`opInfo`), which is what makes
  the round-trip property provable.
- **Specification by enumeration.** `Logic.Prop.Semantics` decides everything by trying every assignment. It is slow but
  obviously correct, so the tests use it as the reference for the simplifier, the normal forms and the SAT solvers.
- **Two CNF routes.** Distribution (`clausesOf`) keeps equivalence but can grow exponentially. Tseitin keeps only
  satisfiability but grows linearly. The CLI uses Tseitin for SAT by default (`--naive-cnf` switches).
- **Integer CNF for the solvers.** `encodeClauses` numbers the formula's own variables first (alphabetically), so models
  can be mapped back and the brute-force order matches the truth-table order.
- **DPLL favours clarity over speed.** The clause list is rebuilt for every assigned literal. That makes the proof
  direct (docs/proofs/05-dpll.md) and keeps the heuristics comparable. Watched literals and clause learning (CDCL) are
  deliberately left out.
- **Predicate models are validated before evaluation.** The evaluator can then assume that every variable is bound,
  every predicate exists with the right arity and every quantifier has a domain. Recursive definitions are rejected, so
  evaluation terminates.
- **The CLI returns its output.** `runCli :: [String] -> IO Output` returns standard output, standard error and the exit
  code instead of printing them. The test suite checks complete outputs, including the examples shown in the README.
- **Reproducible experiments.** `Logic.Random` implements SplitMix64. Instances depend only on the seed, and every
  solver gets the same instances.

## Extension points

- New rewrite rule: add a constructor to `Rule`, a case to `rewriteRoot`, a row to the table in
  docs/proofs/03-simplification.md and an example test. The existing properties (soundness, strict size decrease) then
  cover it.
- New DPLL heuristic: add a constructor to `Heuristic` and a case to `chooseLiteral`. The CLI, the benchmarks and the
  agreement tests pick it up automatically.
- Grounding predicate logic to SAT (a possible later extension, out of scope now): translate a finite model's predicates
  into propositional variables `P_v`, expand the quantifiers into conjunctions and disjunctions, and reuse `Tseitin` and
  `DPLL`.
