# Typed first-order clauses and a unit superposition example

The bridge starts with a typed `FOL.Formula` over a declared finite context.
`decode` turns a clausal matrix into a list of signed predicate and equality
atoms. `decode_holds_closed` proves that successful decoding gives the same
truth value in every structure as the universally closed input. The worked
refutation reuses the ATP theoremhood convention from [#5741] and validates
indexed lines with the existing `DerivationSystem`. [ATP conventions] ·
[Bridge definitions] · [Bridge theorems]

## From typed syntax to a closed clause

The TPTP language guide distinguishes untyped FOF, where variables have explicit
binders, from CNF, where clause variables are implicitly universally quantified.
It also distinguishes axiom-like inputs, FOF conjectures and negated conjectures.
The examples below are hand-elaborated into a single-sorted instance of
Silmaril's many-sorted syntax. The typed input fixes the signature, the context
coordinates, and the argument and result sorts before the bridge runs.
[TPTP language guide] · [TPTP grammar] · [Typed FOL]

The matrix grammar admits an equality or predicate atom, an atom's negation,
falsity, and binary disjunction of accepted matrices. The native FOL basis
represents falsity by `¬⊤` and disjunction by `¬(¬p ∧ ¬q)`. The explicit
well-formedness premise is `decode p = some c`. The type of `p` already
enforces scoping, arity, and sort agreement for all terms. Decoding retains
literal polarity, left-to-right occurrence order, and duplicates. Encoding a
list as a matrix and decoding it again recovers the list exactly. [Bridge theorems]

At each assignment, the bridge uses the ATP signed-literal convention and
`Gentzen.Clausal.ClauseSat`, which asks for one true literal. It then quantifies
the *whole disjunction* over the clause's context. Different assignments may
satisfy different literals. Each derivation judgment carries its own context,
so the proof does not need a fixed assignment space across clauses. The
equivalence refers to the closure over precisely the declared coordinates,
including any unused coordinates. The institution permits empty sort carriers.
For a TPTP clause, supply its variables as the context in the single nonempty
individual sort. The example constant `a` already forces its sort to be
inhabited. [Bridge definitions] · [Typed FOL] · [ATP conventions]

## Worked derivation

```tptp
fof(identity, axiom, ! [X] : (f(X) = X)).
fof(goal, conjecture, f(f(a)) = f(a)).
```

The first input is the universal closure of the equation matrix. The ATP
refutation input pairs it with the negated ground goal. The example proves that
these particular typed matrices decode to the premises cited on lines 0 and 1.
[Example definitions] · [Example theorems]

| Line | Clause | Justification |
| --- | --- | --- |
| 0 | `f(X) = X` | Assumption, universally closed |
| 1 | `f(f(a)) != f(a)` | Negated conjecture |
| 2 | `f(a) != f(a)` | Rewrite line 1 from line 0 at the immediate argument of the outer `f`, using `X ↦ a` |
| 3 | Empty clause | Ground equality resolution from line 2 |

Bachmair and Ganzinger's left superposition rule uses a most general unifier
at a nonvariable occurrence, a reductive source equality, and an eligible
target disequality. In the nonselective rule the instantiated target literal
is maximal and its rewritten side is strictly above the other side for
comparable ground terms. In this example, both premises are units, the
occurrence is the application `f(a)`, and `X ↦ a` is most general for
matching `f(X)` with that ground occurrence. Lean checks the two required
directions, `f(a) > a` and `f(f(a)) > f(a)`, using symbol count on this
unary ground signature. The rule interface accepts a caller-supplied
comparison and does not assert the reduction-order laws for it. [Bachmair–Ganzinger, §3] ·
[Example definitions]

`Step.intoDisequality` requires a positive unit source, a supplied well-sorted
ground substitution and a ground negative unit target of the displayed form.
The constructor fixes the replaced argument and checks both instantiated
comparisons. `locallySound` evaluates the substitution as an assignment to
the source, then transports the disequality by congruence of the target
operation. A reflexive ground disequality gives the empty clause. The example
proves `LinesValid` for the four lines and then `problem.Valid` for the
original theorem query. A second example decodes
`cnf(mixed, axiom, (p(X) | f(X) != X | p(X))).` to three signed occurrences
in that order. [Bridge definitions] · [Example theorems]

## Boundary of the study

- **Input.** The TPTP snippets identify the inputs that were transcribed.
  This slice starts at typed syntax. TPTP byte parsing, name resolution,
  role processing and signature elaboration are outside that interface.
  The existing unsorted S-expression frontend targets `UFOL`. It has a
  different input grammar and is separate from this bridge. [Unsorted frontend]
- **Substitution.** The rule reuses `Pattern.instantiate` and its evaluation
  theorem on `EQ.Term`. The repository also has capture-avoiding substitution
  under sorted FOL binders in the tableau calculus, and symbol translation along
  signature morphisms in the FOL institution. This rule uses a supplied
  ground substitution and a syntactically matched target. It does not compute
  unifiers, certify most-generality, or standardize pairs of open premises
  apart. [Sorted term substitution] · [Sorted formula substitution] · [Typed FOL]
- **Ordering and proof replay.** The clause list order records occurrences.
  Inference orientation uses the separate term comparison. Unit premises
  avoid a general literal ordering, maximality test, or selection algorithm.
  The Lean proofs validate local rule instances and their earlier-line
  citations. They provide no Boolean superposition checker, TSTP proof
  importer, inference search, saturation or completeness theorem.
  [Indexed lines] · [Bridge theorems]
- **Equivalence and witnesses.** The bridge preserves and reflects truth
  under the same assignment, and preserves and reflects closed satisfaction
  in the same structure. A model witness transfers in either direction by
  keeping that structure. Skolemization usually yields equisatisfiability
  across signatures. A proof of that claim needs a model expansion interpreting
  fresh Skolem symbols by suitable existential witnesses and a reduct that
  recovers a source model from a target model. For example, going from
  `∀x ∃y R(x,y)` to `∀x R(x,f(x))` requires a witness function in the expansion.
  This slice introduces no new signature symbols during translation, performs
  no Skolemization, and gives no general FOF-to-CNF or answer-witness
  extraction procedure. [ATP conventions]

## Checks

```sh
lake build --wfail +Silmaril.Logic.ATP.Superposition.Example.Thms
make check CHECK_TARGETS='+Silmaril.Logic.ATP.Superposition.Example.Thms'
```

[#5741]: https://github.com/hiloopai/silmaril-lean/pull/5741
[ATP conventions]: atp-conventions.md
[Bridge definitions]: ../../../Silmaril/Logic/ATP/Superposition/Defs.lean
[Bridge theorems]: ../../../Silmaril/Logic/ATP/Superposition/Thms.lean
[Example definitions]: ../../../Silmaril/Logic/ATP/Superposition/Example/Defs.lean
[Example theorems]: ../../../Silmaril/Logic/ATP/Superposition/Example/Thms.lean
[Typed FOL]: ../../../Silmaril/Logic/Institution/Examples/FirstOrder.lean
[Unsorted frontend]: ../../../Silmaril/Logic/Institution/Examples/Unsorted/SExp/Defs.lean
[Sorted term substitution]: ../../../Silmaril/Logic/Egg/Core/Explanation.lean
[Sorted formula substitution]: ../../../Silmaril/Logic/Tableau/FirstOrder/Thms.lean
[Indexed lines]: ../../../Silmaril/Logic/Consequence/Derivation/Defs.lean
[TPTP language guide]: https://tptp.org/UserDocs/TPTPLanguage/TPTPLanguage.shtml#AnnotatedFormulae
[TPTP grammar]: https://bnf.tptp.org/
[Bachmair–Ganzinger, §3]: https://doi.org/10.1093/logcom/4.3.217
