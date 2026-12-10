# Milawa Level 1

Import `Silmaril.Logic.Milawa.Defs` for the abstract level interface and
`Silmaril.Logic.Milawa.Level1.Thms` for the Level 1 checker and its theorems.
Use explicit imports to access these modules. Lake checks them through the
standard library build.

## Source pin and rule coverage

The reference is Jared Davis's standalone Milawa in the ACL2 **8.7** release,
commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The pin covers the dispatcher,
its term and formula recognizers, rule helpers and base primitives.

| File under `books/projects/milawa` | SHA-256 |
| --- | --- |
| [`milawa2.lsp`][standalone] | `0a1b7b652d001c1ea165fd0654f56c1e32542c1e42631bff9ec9bfc40ac03431` |
| [`ACL2/logic/proofp.lisp`][acl2-proofp] | `2850a4ab8b65d8b6547c7d20e7bcf015d40e309184bf26b62b87e4b52972b6f6` |

The live `logic.appeal-step-okp` dispatches in the order below.
`logic.flag-proofp` checks every subappeal recursively. The ACL2 development
checker has a `skip` rule in its local body and excludes it from its export.
The standalone checker and this formalization reject `SKIP` and unknown tags.
[Standalone dispatcher][dispatcher] · [ACL2 development dispatcher][acl2-dispatcher]

Here `A`, `B` and `C` are formulas. Premise order is significant where the
guard checks a tuple. Except for instantiation and induction, extras must be NIL.

| Rule | Premises and required conclusion | Local arity check |
| --- | --- | --- |
| `AXIOM` | No premises. Conclusion is an exact member of the axiom table. | Conclusion |
| `THEOREM` | No premises. Conclusion is an exact member of the previously proved theorem table. | Conclusion |
| `PROPOSITIONAL-SCHEMA` | No premises. Conclude `¬A ∨ A`. | `A` |
| `FUNCTIONAL-EQUALITY` | No premises. The conclusion is a right-associated chain of negative argument equalities ending in equality of two named calls. The two names agree and the two argument lists match the two sides of the equalities in order. Zero arguments gives an unguarded equality between the same nullary calls. | Conclusion |
| `BETA-REDUCTION` | No premises. The left side of the equality is an applied lambda, and the right side is its body with the actuals simultaneously substituted for the formals. | Conclusion |
| `EXPANSION` | From `B`, conclude `A ∨ B`. | `A` |
| `CONTRACTION` | From `A ∨ A`, conclude `A`. | Inherited from premises |
| `ASSOCIATIVITY` | From `A ∨ (B ∨ C)`, conclude `(A ∨ B) ∨ C`. | Inherited from premises |
| `CUT` | From `A ∨ B` followed by `¬A ∨ C`, conclude `B ∨ C`. | Inherited from premises |
| `INSTANTIATION` | From `A`, conclude its simultaneous substitution by the extras. An empty map is allowed. Lookup takes the first binding. Substitution visits the actuals of an applied lambda and leaves its body intact. | Conclusion |
| `INDUCTION` | Extras specify a measure and matched case formulas and substitution rows. All generated obligations below must occur among the immediate subappeal conclusions. Premise order and multiplicity do not matter. | Inherited from the basis premise |
| `BASE-EVAL` | No premises. Conclude equality between a primitive applied to correctly many quotes and the exact quoted result. | Left-hand call |

For induction with claim `F`, measure `m`, cases `qᵢ` and substitutions `σᵢⱼ`, the
checker generates these formulas.

- Basis `F ∨ q₁ ∨ ⋯ ∨ qₙ`, with the singleton disjunction represented by `F`.
- For each case, `F ∨ ¬qᵢ ∨ (¬F)[σᵢ₁] ∨ ⋯ ∨ (¬F)[σᵢₖ]`.
- Ordinalhood `ORDP(m) = 'T`.
- For each substitution of each case, `¬qᵢ ∨ ORD<(m[σᵢⱼ], m) = 'T`.

The disjunctions associate to the right. The source uses membership and subset
checks for these obligations. Additional subappeals are allowed and checked.
The typed extras pair the case formulas with their substitution rows and
represent the source equal-length condition by construction.
[Rule definitions][rules] · [Induction definitions][induction]

Base evaluation covers `IF`, `EQUAL`, `CONSP`, `CONS`, `CAR`, `CDR`, `SYMBOLP`,
`SYMBOL-<`, `NATP`, `<`, `+` and `-`. Only NIL is false. Car and cdr of atoms
return NIL, symbol ordering compares names after replacing non-symbols with NIL,
and arithmetic replaces non-naturals with zero. Subtraction truncates at zero.
Addition at or above `2^30` aborts in the pinned source and fails closed here.
[Standalone primitives][primitives] · [Base-evaluation rule][base-rule]

The interface starts with typed appeals over the standalone reader's object
domain of nonnegative integers, Milawa-package symbols and cons cells. It
represents proper argument and subappeal lists by construction. A source list
predicate that ignores a final atom, such as `logic.sigmap`, is represented by
the cons spine. An atomic instantiation extra therefore denotes an empty map.
Fixed-size tuples, including induction's outer extras, still require their
source shape before use as typed data. `Term.wellFormed` checks reserved names,
matching lambda formal and actual counts, unique formals and closure of the
lambda body over its formals. The rule correspondence above records the source transcription. The checked
Lean theorems start at the typed interface.
Raw Lisp decoding and a formal equivalence from serialized Lisp are outside
this interface.
[Standalone object recognizer][objects] · [Syntax recognizers][syntax]

## Proof contract

`Level Input` exposes `check : Context → Input → Option Formula`. An appeal
supplies a claimed conclusion. `Level1.accepts_iff` identifies a successful result
with that exact claim and a successful tree check. The checker uses the ordered
arity table and the separate axiom and theorem lists. The context also records
function definitions. To make a definition equation available to the
`AXIOM` rule, the caller includes that equation in the axiom table, which
is the table named by the source dispatcher.

`Level1.Derives ctx f` is the inductive closure of syntactic rule steps in the
same context. `Level1.derives_iff_checked` proves both directions between
derivability and existence of a checked appeal. `Level1.derives_wellFormed`
proves that the rule-local arity checks imply arity checking for each derived
conclusion.

`Context.Satisfies ctx interpret` requires that the registered defining
equations, axioms and previously proved theorems hold under all valuations.
`Level1.Compatible interpret` requires agreement with successful base
evaluations and well-foundedness of the relation `ORD<(x,y) = 'T` restricted to
`ORDP(x) = 'T` and `ORDP(y) = 'T`. From these premises,
`Level1.derives_sound` proves model validity. Its induction case takes the
inverse image of the well-founded relation along evaluation of the measure
and uses the checked decrease formulas to justify recursive uses of the
claim. The compatibility premise specifies the semantic obligation of a
caller-supplied ordinal interpretation. The regression file constructs a
compatible model with natural ordinal values. Constructing the historical
initial model, replaying appeals, and executing checker switches are outside
this development.

For any input type, `Level.Contract` requires contextual Level 1 derivability
of each checked conclusion. A `Level.Refines` witness gives a reduction
function together with a checked lower-level input at every successful upper
check. `Level.Refines.trans` composes those functions and preserves the
checked formula and context. `Level.Refines.contract` transfers the contract
from a lower checker, and `Level.Contract.sound` obtains the compatible-model
result.

## Checks

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level1.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level1/Tests.lean
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests'
```

The Lean regression module checks successful cases for all 12 methods, rejection of
malformed or missing premises, the runtime addition boundary, and the reuse of
the refinement contract. It prints kernel axiom dependencies for the public
theorems.

[standalone]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp
[acl2-proofp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp
[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L935-L976
[acl2-dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L1150-L1192
[rules]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L526-L776
[induction]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L858-L930
[primitives]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L78-L113
[base-rule]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L782-L853
[objects]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1854-L1869
[syntax]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L320-L518
