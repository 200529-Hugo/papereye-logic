# Correctness proofs

These documents prove the correctness of selected algorithms of PaperEye Logic. Each proof states its definitions and
assumptions explicitly. Each main theorem is also checked by a QuickCheck property in `test/`. A proof explains why the
implementation is right, and the property checks that the code matches the proof.

| Document                                              | Main results                                                                 | Code                                     | Tests             |
|-------------------------------------------------------|------------------------------------------------------------------------------|------------------------------------------|-------------------|
| [00 Preliminaries](00-preliminaries.md)               | Syntax, semantics, equivalence, compositionality                             | `Logic.Prop.Syntax`, `Logic.Prop.Eval`   | `PropSpec`        |
| [01 Parsing](01-parsing.md)                           | Printing then parsing returns the same tree                                  | `Logic.Prop.Parser`, `Logic.Prop.Pretty` | `LexerParserSpec` |
| [02 Normal forms](02-normal-forms.md)                 | NNF, CNF and DNF are equivalent and well formed; a $2^k$ lower bound for CNF | `Logic.Prop.NormalForm`                  | `NormalFormSpec`  |
| [03 Simplification](03-simplification.md)             | Soundness, termination within $\lvert\varphi\rvert-1$ steps, normal form     | `Logic.Prop.Simplify`                    | `SimplifySpec`    |
| [04 Tseitin](04-tseitin.md)                           | Equisatisfiability, model correspondence, linear size                        | `Logic.Prop.Tseitin`                     | `NormalFormSpec`  |
| [05 DPLL](05-dpll.md)                                 | Soundness, completeness, termination                                         | `Logic.SAT.DPLL`                         | `SATSpec`         |
| [06 Predicate evaluation](06-predicate-evaluation.md) | Agreement with Tarski semantics, termination, correct witnesses              | `Logic.Pred.Eval`, `Logic.Pred.Model`    | `PredSpec`        |

Scope: the proofs are about the algorithms as implemented, at the level of their Haskell definitions. They assume that
GHC compiles the program faithfully and that the library functions behave as documented (`Data.Map`, `Data.Set`). They
are written on paper and have not been checked by a proof assistant. That is a possible extension (for example in Agda
or with LiquidHaskell).
