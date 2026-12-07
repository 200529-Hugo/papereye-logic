# PaperEye Logic: implementation and experimental evaluation

## Abstract

PaperEye Logic is a command-line logic engine written in Haskell. The parser, the transformations and the SAT solvers
are written from scratch on top of `base` and `containers`. This report states what was built, how its correctness is
established and what the experiments show about its algorithms. Correctness rests on paper
proofs ([docs/proofs](../proofs/README.md)), each mirrored by QuickCheck properties, plus 164 unit and property tests.
Four experiments compare brute force with DPLL and its branching heuristics, and the distribution CNF with the Tseitin
CNF. The main findings:

1. DPLL beats brute force by a factor of about 18 at 15 variables and about 290 at 20 variables, and the gap keeps
   growing.
2. Random 3-SAT shows the expected easy-hard-easy pattern. On our grid of ratios (steps of 0.5) the hardness peak lies
   at 4.5, and the satisfiable fraction crosses 50 % at about 4.36, consistent with the threshold estimate of about
   4.26.
3. The heuristic matters: at the hardness peak MOMs needs 4 times fewer decisions than the naive first-literal rule. Its
   running time doubles about every 7.8 variables, against every 6.2 for the first-literal rule, although with 10 data
   points per solver only the MOMs/first difference is borderline significant.
4. On the pigeonhole formulas PHP(h+1, h), every heuristic needed exactly $h!-1$ decisions for $h \le 8$.
5. The distribution CNF of $(a_1\wedge b_1)\vee\dots\vee(a_k\wedge b_k)$ has $2^k$ clauses, the Tseitin CNF $6k-2$.

## 1. Goals

The project combines functional programming, logic, algorithms and formal verification in one application. The
requirements were:

- parse and validate expressions into an abstract syntax tree;
- evaluate, detect variables and build truth tables;
- detect tautologies and contradictions, check equivalence and produce counterexamples;
- simplify, and convert to NNF, CNF and DNF;
- solve SAT with brute force and DPLL;
- evaluate predicate logic over explicit finite models;
- compare the algorithms on performance and complexity.

Predicate logic is only evaluated inside an explicitly defined model. Searching for models (satisfiability of predicate
formulas) is out of scope.

## 2. Design summary

See [architecture.md](../architecture.md) for the module structure. The design choices that matter for this report:

- **Specification by enumeration.** `Logic.Prop.Semantics` answers every semantic question by enumerating assignments.
  It is exponential, but it follows directly from the definitions ([proof 00](../proofs/00-preliminaries.md)). It is the
  oracle against which the faster algorithms are tested.
- **Two CNF translations.** Distribution keeps equivalence. Tseitin keeps only satisfiability, but has linear size.
- **Predicate evaluation by direct recursion.** The evaluator follows the Tarski semantics clause by clause. Its running
  time is polynomial for a fixed formula, with an exponent that grows with the quantifier depth; first-order model
  checking in general is PSPACE-complete when the formula is part of the input (Vardi 1982). The experiments therefore
  focus on the propositional algorithms.
- **DPLL written for proof.** The solver works on explicit clause lists with unit propagation, an optional pure-literal
  rule and one of four branching heuristics: `first` (first literal of the first clause), `occurrences` (most frequent
  literal), `moms` (most occurrences in the shortest clauses) and `jw` (Jeroslow-Wang,
  maximising $\sum 2^{-\lvert C\rvert}$). It has no watched literals and no clause learning. The absolute times are
  therefore far from those of production solvers. Comparisons between configurations remain meaningful, because all
  configurations share the same data structures.

## 3. Correctness

The project verifies correctness in three layers.

| Layer                                       | What it establishes                                                                                                                                                                                                                                                                                             | Where                              |
|---------------------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|------------------------------------|
| Paper proofs                                | Round-trip parsing, equivalence of NNF/CNF/DNF, a $2^k$ lower bound for CNF, soundness and termination of the simplifier, equisatisfiability and model correspondence of Tseitin, soundness/completeness/termination of DPLL, agreement of predicate evaluation with Tarski semantics, correctness of witnesses | [docs/proofs](../proofs/README.md) |
| Property tests (QuickCheck, 300 cases each) | The same theorems on random formulas, CNFs and models, against the enumeration oracle                                                                                                                                                                                                                           | `test/*Spec.hs`                    |
| Unit and golden tests (Hspec)               | Concrete laws, error positions, model validation errors, the exact outputs shown in the README                                                                                                                                                                                                                  | `test/*Spec.hs`                    |

The proofs and the tests support each other. While the test suite was being built, a property test exposed a wrong
*expectation*: a test assumed that the distribution CNF turns $A\wedge\neg A$ into $\bot$. Proof 02 makes clear why it
cannot. Normalisation removes tautological clauses, but a contradiction spread over several clauses survives. The test
was corrected, not the code.

The test suite runs in about 0.5 s. That is only possible because the properties that brute-force Tseitin CNFs use small
formulas: every gate adds a variable, so brute force on a Tseitin CNF is exponential in the formula size, not just in
the number of original variables.

## 4. Experimental method

**Hardware and software.** Apple M2, macOS (Darwin arm64), GHC 9.10.3. Library compiled with `-O1`, executable with
`-O2`. Full details are in `data/environment.txt`.

**Instances.**

- *Random 3-SAT*: every clause picks 3 distinct variables uniformly at random and negates each with probability 1/2. The
  generator is SplitMix64 (`Logic.Random`), so every instance is fixed by its seed (2026 plus an offset per data point).
- *Pigeonhole* PHP(h+1, h): h+1 pigeons, h holes, unsatisfiable.
- *CNF size family*: $(a_1\wedge b_1)\vee\dots\vee(a_k\wedge b_k)$.

**Measurements.** Wall-clock time of a fully forced solver run, with instance generation excluded. Medians are reported
because the distributions are heavily skewed. For every random data point, all solvers receive the same instances. Brute
force is skipped above 20 variables. Decision and conflict counts are deterministic, while timings vary from run to run
by roughly ±10 % on this machine.

**Reproduction.** `sh bench/run-all.sh` regenerates every CSV in `docs/research/data/`. Up to the timing columns the
output is identical across runs. The test suite checks this on small configurations (a ratio run with 8 variables and 3
instances, and the CNF-size table up to $k = 3$), not on the full CSVs. The data in this report were produced by the
commands in `bench/run-all.sh` with the source code of version 0.1.0.0. The script now also writes the cabal version and
a hash of `src/` to `environment.txt`; the file in this repository was produced before that was added, so it lists only
the date, machine, GHC version and build flags.

## 5. Results

### 5.1 Brute force versus DPLL (scaling at ratio 4.26)

Median time in ms over 30 instances per row (`data/scaling.csv`):

| Variables |  brute | dpll-first | dpll-occurrences | dpll-moms | dpll-jw |
|----------:|-------:|-----------:|-----------------:|----------:|--------:|
|        10 |  0.116 |      0.057 |            0.064 |     0.068 |   0.070 |
|        15 |  1.789 |      0.098 |            0.098 |     0.100 |   0.118 |
|        20 | 80.108 |      0.281 |            0.311 |     0.276 |   0.274 |
|        40 |    n/a |      5.443 |            2.164 |     1.518 |   1.824 |
|        60 |    n/a |     42.406 |           20.143 |    11.217 |  13.856 |
|        75 |    n/a |    201.997 |           44.488 |    35.830 |  28.054 |

A least-squares fit of $\log_2(\text{median time})$ against the number of variables (30 to 75 variables in steps of 5
for DPLL, 10 points; 5 to 20 for brute force, 4 points) gives these doubling distances. The interval is the doubling
distance for the fitted slope ±2 standard errors, a rough 95 % range:

| Solver           | Time grows per variable | Doubles every | ±2 SE range | $R^2$ |
|------------------|------------------------:|--------------:|------------:|------:|
| brute            |                   ×1.87 | 1.1 variables |  1.0 to 1.2 | 0.995 |
| dpll-first       |                   ×1.12 | 6.2 variables |  5.7 to 6.9 |  0.98 |
| dpll-occurrences |                   ×1.11 | 6.9 variables |  5.6 to 9.0 |  0.90 |
| dpll-moms        |                   ×1.09 | 7.8 variables |  6.9 to 8.9 |  0.97 |
| dpll-jw          |                   ×1.09 | 7.8 variables | 6.2 to 10.3 |  0.89 |

The ranges overlap. Only `moms` against `first` is (just) separated; `jw` and `occurrences` cannot be distinguished from
`first` by these fits. The decision counts of §5.3 give clearer evidence for the heuristics.

For brute force, the better evidence is the number of assignments it checks, which does not depend on timing. Its median
grows by a factor of 1.98 per variable (fit over 5 to 20 variables), and the fraction of the $2^n$ assignments checked
stays between 0.32 and 0.64. Stopping early at the first model therefore changes the constant, not the base. The time
grows a little slower (×1.87), because of fixed overhead at small $n$: the time per assignment falls from 375 ns at 5
variables to about 145 ns at 20, and a fit over 10 to 20 variables alone gives ×1.92. The worst case
is $\Theta(2^n\cdot m)$, but checking an assignment usually stops at the first falsified clause, so in practice the cost
per assignment is close to constant.

DPLL is also exponential, as it must be on hard random instances (SAT is NP-complete: Cook 1971, Levin 1973), but with a
much smaller base. At 20 variables, `dpll-moms` and `dpll-jw` are about 290 times faster than brute force (`first` 285,
`occurrences` 258); at 15 variables the factor is about 18 for every heuristic but `jw` (15).

### 5.2 The phase transition

With 50 variables and 50 instances per ratio (`data/ratio-n50.csv`):

| m/n                         |  3.0 |  3.5 |  4.0 |       4.5 |      5.0 |  6.0 |  8.0 |
|-----------------------------|-----:|-----:|-----:|----------:|---------:|-----:|-----:|
| fraction satisfiable        | 1.00 | 1.00 | 0.86 |      0.36 |     0.08 | 0.00 | 0.00 |
| dpll-first median decisions |   14 |   18 | 50.5 | **154.5** |      104 |   65 | 27.5 |
| dpll-moms median decisions  | 15.5 |   16 | 20.5 |    **39** |     30.5 |   20 |   11 |
| dpll-moms median ms         | 0.52 | 0.68 | 1.60 |      6.82 | **7.35** | 6.48 | 5.05 |

The fraction of satisfiable instances falls from 0.86 to 0.36 between the ratios 4.0 and 4.5. Linear interpolation puts
the 50 % point at about 4.36. The search effort, measured in decisions, peaks at 4.5 for every heuristic; with steps of
0.5 the peak cannot be located more precisely. This reproduces the well-known easy-hard-easy pattern of random 3-SAT.
Mitchell, Selman and Levesque (1992) observed the hardness peak and the 50 % point near ratio 4.3. Crawford and Auton (
1996) estimated the crossover point at about 4.26, and the cavity method of statistical physics gives 4.267 (Mertens,
Mézard and Zecchina 2006). For $k = 3$ the threshold value is not proved; Friedgut (1999) proved that the transition is
sharp, with a threshold that may depend on $n$. Given the small $n$ and the coarse grid, a 50 % point of about 4.36
at $n = 50$ is consistent with these estimates. Below the threshold most instances have many models and are found
quickly. Above it, contradictions appear after a few decisions. Close to the threshold, the solver has to explore long
before it finds either a model or a refutation.

The median *time* of `dpll-moms` stays high just beyond the peak (ratio 5.0), although the number of decisions drops.
Each decision is more expensive there, because there are more clauses to simplify. The two cost measures are different,
which is a reason to report both.

The 16-variable sweep (`data/ratio-n16.csv`) shows the same pattern at a smaller scale, and the satisfiable fractions of
brute force and DPLL agree at every ratio. (The CSV only records fractions per ratio; agreement on every single instance
is what the property test "agrees with brute force for every heuristic" checks on random CNFs.) For brute force the time
*rises* with the ratio and then levels off at about 10 ms. Unsatisfiable instances force it through all $2^{16}$
assignments no matter how constrained they are, so the over-constrained instances that are easy for DPLL are the worst
case for brute force.

### 5.3 Branching heuristics and the pure-literal rule

- **Heuristic.** At the hardness peak (50 variables, ratio 4.5), `moms` needs 4.0 times fewer decisions than `first` (39
  against 154.5) and is 3.4 times faster. `jw` is close to `moms`, and `occurrences` lies in between. The heuristics
  that prefer literals in short clauses perform best, because a short clause becomes a unit soon after one of its
  literals is falsified, so propagation can take over the search.
- **Pure literals.** On random 3-SAT, disabling the rule (`dpll-moms-nopure`) makes no consistent difference near and
  above the threshold, where hardly any literal is pure. Below the threshold it raises the decision count (25 against 2
  at ratio 1.0, 12.5 times) and the time about 4 times (0.146 against 0.034 ms at ratio 1.0, 2.7 times at 1.5), although
  both stay far below 1 ms. At ratios 4.5 and above, `nopure` is slightly faster at all eight ratios (3 to 8 %) with
  equal or fewer decisions: the pure-literal pass costs time but finds hardly anything. That difference is within the
  timing noise of about ±10 %, so we do not draw a conclusion from it.

### 5.4 Pigeonhole formulas

`data/pigeonhole.csv`, median of 3 runs:

| h (holes) | variables | clauses | decisions (all four heuristics) | $h! - 1$ | dpll-moms ms | moms without pure literals: decisions | brute ms |
|----------:|----------:|--------:|--------------------------------:|---------:|-------------:|--------------------------------------:|---------:|
|         3 |        12 |      22 |                               5 |        5 |        0.060 |                                     8 |    0.401 |
|         4 |        20 |      45 |                              23 |       23 |        0.313 |                                    51 |  145.593 |
|         5 |        30 |      81 |                             119 |      119 |        1.888 |                                   374 |      n/a |
|         6 |        42 |     133 |                             719 |      719 |       11.993 |                                 3 245 |      n/a |
|         7 |        56 |     204 |                           5 039 |    5 039 |       84.975 |                                32 780 |      n/a |
|         8 |        72 |     297 |                          40 319 |   40 319 |      706.906 |                               378 343 |      n/a |

All four heuristics need **exactly $h!-1$ decisions** and $h!$ conflicts. The second number follows from the first: on
an unsatisfiable input the search tree is a binary tree whose leaves are the conflicts, so conflicts = decisions + 1 for
every unsatisfiable run. The regularity is therefore one fact, $h!$ conflict leaves, and it is measured for $h \le 8$,
not proved. A plausible explanation is the symmetry of PHP: whatever literal the heuristic picks, unit propagation and
pure literals leave a smaller pigeonhole-like problem, so the search tree has the same shape. Its growth is factorial,
hence super-exponential in $h$. In terms of the number of variables $n = h(h+1)$ it
is $h! = 2^{\Theta(h\log h)} = 2^{\Theta(\sqrt n\log n)}$. This matches the theory: DPLL refutations are tree-like
resolution proofs, and resolution needs exponential size for PHP (Haken 1985). No branching heuristic can avoid this.
Only stronger proof systems can (for example, symmetry handling or cardinality reasoning). Here, unlike on random 3-SAT
near and above the threshold, the pure-literal rule makes a large difference: 9.4 times fewer decisions at $h = 8$.

### 5.5 Distribution CNF versus Tseitin CNF

`data/cnf-size.csv` for $(a_1\wedge b_1)\vee\dots\vee(a_k\wedge b_k)$:

|  k | distribution clauses | distribution literals | Tseitin variables | Tseitin clauses | Tseitin literals |
|---:|---------------------:|----------------------:|------------------:|----------------:|-----------------:|
|  4 |                   16 |                    64 |                15 |              22 |               50 |
|  8 |                  256 |                 2 048 |                31 |              46 |              106 |
| 12 |                4 096 |                49 152 |                47 |              70 |              162 |

The measurements match the analysis exactly. Distribution produces $2^k$ clauses of $k$
literals. [Proof 02](../proofs/02-normal-forms.md) (Theorem 2.5) shows that *every* equivalent CNF needs at least $2^k$
clauses, so this cannot be improved without giving up equivalence. Tseitin gives up equivalence and produces $4k-1$
variables (the $2k$ original ones plus $2k-1$ fresh ones), $6k-2$ clauses and $14k-6$ literals. This is why `sat` feeds
Tseitin CNFs to DPLL by default.

## 6. Threats to validity

- **Implementation, not algorithm.** Absolute times reflect a deliberately simple, list-based DPLL. A watched-literal
  implementation would change the constants and the relative cost of a decision against a propagation. The decision and
  conflict counts do not depend on these data structures.
- **Small instances.** The instances are small by SAT standards: at most 75 variables for random 3-SAT. The fitted
  growth rates hold for this range only.
- **Sample size.** 30 to 50 instances per point, and 10 points per DPLL growth fit (4 for brute force). The fitted
  doubling distances have wide uncertainty ranges (§5.1). The ratio-4.26 instances have very skewed hardness, so the
  medians are more stable than the means, but they still vary visibly between neighbouring points (see 45 against 50
  variables).
- **One machine.** All timings come from one machine, with no control over other processes. Repeated runs differed by
  about ±10 % in time and not at all in the counts.
- **The PHP regularity** of $h!-1$ decisions was observed for $h\le 8$ and four heuristics. It is not proved for
  general $h$.

## 7. Conclusion

All required capabilities are implemented and tested. The central algorithms have paper proofs of correctness and
termination, mirrored by property tests against an enumeration oracle. The experiments confirm the complexity analysis:

- brute force checks about twice as many assignments with every extra variable;
- DPLL is exponential with a much smaller base, depending on the heuristic;
- random 3-SAT is hardest near the satisfiability threshold (at ratio 4.5 on our grid of steps of 0.5, close to the
  estimated threshold of about 4.26);
- pigeonhole formulas force factorial DPLL search;
- equivalence-preserving CNF can be exponentially larger than equisatisfiable CNF.

## 8. Possible extensions

- Grounding predicate logic over finite models to SAT (Corollary 6.3), which would allow model finding.
- CDCL with watched literals, as a third solver to compare with.
- Machine-checked proofs, in Agda or with LiquidHaskell.
- Symmetry breaking or cardinality constraints for pigeonhole-like problems.

## References

- S. A. Cook. The complexity of theorem-proving procedures. *STOC*, 1971.
- J. M. Crawford, L. D. Auton. Experimental results on the crossover point in random 3-SAT. *Artificial Intelligence*
  81, 1996.
- M. Davis, G. Logemann, D. Loveland. A machine program for theorem-proving. *CACM* 5(7), 1962.
- E. Friedgut. Sharp thresholds of graph properties, and the k-sat problem. *Journal of the AMS* 12(4), 1999.
- A. Haken. The intractability of resolution. *Theoretical Computer Science* 39, 1985.
- R. G. Jeroslow, J. Wang. Solving propositional satisfiability problems. *Annals of Mathematics and AI* 1, 1990.
- L. A. Levin. Universal sequential search problems. *Problems of Information Transmission* 9(3), 1973.
- S. Mertens, M. Mézard, R. Zecchina. Threshold values of random K-SAT from the cavity method. *Random Structures &
  Algorithms* 28(3), 2006.
- D. Mitchell, B. Selman, H. Levesque. Hard and easy distributions of SAT problems. *AAAI*, 1992.
- G. L. Steele, D. Lea, C. H. Flood. Fast splittable pseudorandom number generators. *OOPSLA*, 2014.
- G. S. Tseitin. On the complexity of derivation in propositional calculus. In A. O. Slisenko (ed.), *Studies in
  Constructive Mathematics and Mathematical Logic, Part II*, 1968 (English translation 1970).
- M. Y. Vardi. The complexity of relational query languages. *STOC*, 1982.
