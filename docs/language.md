# Input language

PaperEye Logic reads two kinds of input:

- **Propositional formulas**, given directly on the command line.
- **Predicate-logic formulas over finite domains of integers**, given on the command line (with explicit domains) or in
  a `.logic` model file.

Every operator has an ASCII and a Unicode spelling. Output is Unicode by default and ASCII with `--ascii`.

## Lexical structure

| Token         | Spellings                                                                         |
|---------------|-----------------------------------------------------------------------------------|
| negation      | `!` `~` `¬`                                                                       |
| conjunction   | `&` `&&` `/\` `∧`                                                                 |
| disjunction   | `\|` `\|\|` `\/` `∨`                                                              |
| exclusive or  | `^` `⊕`                                                                           |
| implication   | `->` `=>` `→` `⇒`                                                                 |
| biconditional | `<->` `<=>` `↔` `⇔`                                                               |
| true / false  | `true` `T` `⊤` `1` / `false` `F` `⊥` `0` (`1`/`0` only in propositional formulas) |
| quantifiers   | `forall` `∀`, `exists` `∃`, `in` `∈`                                              |
| arithmetic    | `+` `-` `*` `·`                                                                   |
| comparison    | `=` `==`, `!=` `/=` `≠`, `<`, `>`, `<=` `≤`, `>=` `≥`                             |
| punctuation   | `(` `)` `{` `}` `,` `.` `..` `:`                                                  |

- **Identifiers** start with a letter or `_` and continue with letters, digits, `_` or `'`. Unicode letters are
  allowed (the Tseitin transformation names its auxiliary variables `τ1`, `τ2`, …).
- **Reserved words**: `true`, `false`, `T`, `F`, `forall`, `exists`, `in`, `domain`, `predicate` and `formula`. They
  cannot be used as variable or predicate names.
- **Comments** run from `#` to the end of the line.
- Whitespace is insignificant. Positions in error messages are 1-based lines and columns, counted in Unicode code
  points.
- Error messages name tokens by their Unicode spelling, whichever spelling the input used: `x != y` in a propositional
  formula is reported as an unexpected `'≠'`.

## Propositional formulas

```ebnf
formula  ::= implies { "↔" implies }        (* right-associative *)
implies  ::= or { "→" or }                  (* right-associative *)
or       ::= xor { "∨" xor }                (* left-associative *)
xor      ::= and { "⊕" and }                (* left-associative *)
and      ::= unary { "∧" unary }            (* left-associative *)
unary    ::= "¬" unary | atom
atom     ::= identifier | "⊤" | "⊥" | "(" formula ")"
```

The terminals use the Unicode spelling; every ASCII spelling from the table above is accepted in its place, so `⊤` also
stands for `true`, `T` and `1`, and `⊥` for `false`, `F` and `0`.

Precedence from strongest to weakest: `¬`, `∧`, `⊕`, `∨`, `→`, `↔`. Examples:

| Input          | Read as       |
|----------------|---------------|
| `!A & B`       | `(¬A) ∧ B`    |
| `A \| B & C`   | `A ∨ (B ∧ C)` |
| `A -> B -> C`  | `A → (B → C)` |
| `A -> B <-> C` | `(A → B) ↔ C` |

The printer uses as few parentheses as possible with one exception: it never mixes `∧`, `∨` and `⊕` without parentheses,
so it prints `(A ∧ B) ∨ C`. Parsing the printed text always gives back the same syntax
tree ([proof](proofs/01-parsing.md)).

## Predicate logic

```ebnf
unary      ::= "¬" unary | quantified | atom
quantified ::= ("∀" | "∃") binders ("." | ":") formula
binders    ::= identifier { [","] identifier } [ ("in" | "∈") domain ]
atom       ::= "⊤" | "⊥" | term cmp term | identifier "(" [ term { "," term } ] ")"
             | "(" formula ")"
cmp        ::= "=" | "≠" | "<" | ">" | "≤" | "≥"
term       ::= product { ("+" | "-") product }   (* left-associative *)
product    ::= factor { "*" factor }             (* left-associative *)
factor     ::= "-" factor | number | identifier | "(" term ")"
domain     ::= "{" [ item { "," item } ] "}"
item       ::= integer [ ".." integer ]
```

The connective levels are the same as in propositional logic.

- **Quantifier scope.** A quantifier body extends as far to the right as possible: `∀x. P(x) ∧ Q(x)` means
  `∀x. (P(x) ∧ Q(x))`. Write `(∀x. P(x)) ∧ Q` to end it earlier.
- **Several binders.** `forall x, y in {1..3}. φ` is shorthand for `∀x ∈ {1..3}. ∀y ∈ {1..3}. φ`.
- **Domains** are finite sets of integers: `{1, 2, 3}`, `{1..5}`, `{-2..2, 10}`. Duplicates are ignored and the order is
  irrelevant. A quantifier without a domain ranges over the model's `domain`.
- **Terms** are integers with `+`, `-`, `*` and unary minus. Arithmetic uses unbounded integers, so a term may leave the
  domain: in `∀x ∈ {1..5}. x + 1 > x`, the value of `x + 1` is 6 when `x = 5`.
- **Predicates** are always applied with parentheses and at least one argument, `P(x)` or `R(x, y + 1)`; `P()` is a
  syntax error. A bare identifier is a term, not a formula.

Out of scope by design: infinite domains, function symbols other than `+ - *`, division, symbolic algebra, and searching
for models (satisfiability of predicate formulas).

## Model files (`.logic`)

A model file is a sequence of statements:

```
# Comments start with '#'.
domain = {1, 2, 3, 4, 5}

predicate Even = {2, 4}                # extensional, unary
predicate Less = {(1, 2), (2, 3)}      # extensional, binary (tuples)
predicate Gt(x, y) = x > y             # defined by a formula

formula = forall x. Even(x) -> !Odd(x)
```

| Statement               | Meaning                                                                                                                                                               |
|-------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `domain = {…}`          | The default domain for quantifiers without an explicit domain. At most once.                                                                                          |
| `predicate P = {…}`     | The set of argument values (unary) or tuples (n-ary) for which P holds. Ranges are allowed for unary predicates. All tuples must have the same length.                |
| `predicate P(x, …) = φ` | P holds for the arguments that make φ true. φ may use only its parameters as free variables and may call other predicates, but not (directly or indirectly) P itself. |
| `formula = φ`           | A closed formula to evaluate. A file may contain several.                                                                                                             |

A model is checked before evaluation. Errors name the line of the statement:

- a domain or predicate defined twice;
- a predicate that is not defined, or applied to the wrong number of arguments;
- a free (unbound) variable in a formula;
- a quantifier without a domain when the model has none;
- recursive predicate definitions;
- tuples of different lengths in one predicate;
- a file without any `formula`.

An extensional predicate is false for every argument tuple it does not list, including values outside the domain. An
empty extensional predicate (`predicate P = {}`) has no tuples to fix its arity, so it accepts applications of any arity
and is false for all of them.
