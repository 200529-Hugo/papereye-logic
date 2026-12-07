# Testing

```bash
cabal test                                  # full suite, about 0.5 s
cabal test --test-options='--match "DPLL"'  # a subset
cabal test --test-options='--qc-max-success=2000'  # more QuickCheck cases
```

The suite (`test/Spec.hs`) combines Hspec unit tests with QuickCheck properties at 300 cases each: 164 examples in
total.

| Spec              | Covers                                                                                                                                                                                                                                               |
|-------------------|------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `LexerParserSpec` | ASCII/Unicode tokens, maximal munch, positions, precedence and associativity, error positions and messages, round trips for propositional and predicate formulas                                                                                     |
| `PropSpec`        | Connective truth tables, truth-table order, classical tautologies and contradictions, duality, equivalence laws, correctness of counterexamples                                                                                                      |
| `SimplifySpec`    | Rule examples; soundness of every step, strict size decrease, at most $\lvert\varphi\rvert-1$ steps, normal form, idempotence, one-pass result equals the step-by-step result                                                                        |
| `NormalFormSpec`  | NNF/CNF/DNF equivalence and shape, the $2^k$ blow-up, Tseitin equisatisfiability, model restriction and extension, linear size, fresh names                                                                                                          |
| `SATSpec`         | Brute force order and correctness; DPLL agrees with brute force for every heuristic and with pure literals on or off; models are total and satisfying; Tseitin and distribution routes; random 3-SAT; pigeonhole; DIMACS reading, writing and errors |
| `PredSpec`        | The even/odd example model, evaluation semantics, empty domains, shadowing, finite-expansion laws, quantifier De Morgan, explanation correctness, every model-validation error                                                                       |
| `CLISpec`         | Complete outputs of the commands, including the examples shown in the README, exit codes and benchmark reproducibility                                                                                                                               |

## Generators

`test/Generators.hs` produces:

- formulas over a small pool of variables, so that variables repeat;
- shrinkers that reduce failing cases to minimal formulas;
- random CNFs with up to 10 variables, including empty clauses and complementary literals;
- predicate formulas with explicit domains (including the empty domain), arithmetic and the fixed predicates P/1 and
  R/2.

## The oracle

Most properties compare a fast or structural algorithm with `Logic.Prop.Semantics`, which decides everything by
enumerating assignments and is correct by definition ([proof 00](proofs/00-preliminaries.md)). The DPLL properties
compare with brute force on CNFs. Properties that brute-force a Tseitin CNF use smaller formulas, because every gate
adds a variable.
