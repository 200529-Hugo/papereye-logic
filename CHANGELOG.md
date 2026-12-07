# Changelog

## 0.1.0.0

First version.

- Propositional logic: lexer and parser (ASCII and Unicode), evaluation, truth tables, tautology, contradiction and
  equivalence checks with counterexamples, simplification with rewrite traces, NNF, CNF, DNF and the Tseitin
  translation.
- SAT: brute force and DPLL with four branching heuristics, DIMACS input and output.
- Predicate logic over finite models (`.logic` files), with witnesses and counterexamples.
- Reproducible benchmarks (`bench/run-all.sh`), correctness proofs and a research report.
