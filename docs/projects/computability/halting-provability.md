# Halting sentences and proof certificates

`Silmaril.Logic.Halting` uses a type of problems to keep the program and its input typed. A
`Computation` supplies a type of finite witnesses for each problem and an acceptance predicate.
`Computation.Halts` asserts existence of an accepted witness. The halting room interprets
`Sentence.halts` and `Sentence.nonhalts` as existence and its negation in each model's witness
domain. A machine adapter determines which interpretation is operational. Failure at one fuel
bound leaves unbounded halting open. Problem maps send sentences forward and restrict the
witness family and acceptance predicate in the reverse direction. [Definitions](../../../Silmaril/Logic/Halting/Defs.lean) · [Satisfaction lemmas](../../../Silmaril/Logic/Halting/Thms.lean)

`Theory.Provable` asserts existence of a proof of the translated object-language sentence.
`Theory.RepresentsWitnesses` specifies a proof-producing map for accepted finite runs.
Reflection from proofs to operational truth uses three separate facts. The calculus is sound
for its axioms, its designated model satisfies those axioms, and both translated sentences have
the intended meaning in that model. Together with the witness map, these facts give
`Theory.provable_halts_iff` for the positive sentence. A theorem of negative halting implies
operational nonhalting under the soundness premises. The interface supplies no converse for
negative halting. [Theory definitions](../../../Silmaril/Logic/Halting/Theory/Defs.lean) · [Theory lemmas](../../../Silmaril/Logic/Halting/Theory/Thms.lean)

`Theory.Connectives` adds target conjunction and disjunction with satisfaction laws and proof
introductions. For positive translations, `provable_haltsAnd_iff` and `provable_haltsOr_iff`
characterize the compound theoremhood by the corresponding operational conjunction or
disjunction under the same soundness and witness hypotheses. The disjunctive reflection returns
truth of a branch in the designated computation. An independently encoded machine composition
would need its own connection to these target formulas. [Connective theorems](../../../Silmaril/Logic/Halting/Theory/Connectives/Thms.lean)

### Encoded conjunction and disjunction

The encoding of a combined computation has its own translated sentence. Each bridge direction
is a map of target derivations. An internal implication theorem gives such a map by modus
ponens. The outward AND bridge and conjunction elimination give proofs of both branches. Two
branch proofs, conjunction introduction, and the inward bridge give a proof of encoded AND.
Either branch proof gives encoded OR using disjunction introduction and the inward bridge.
[Bridge definitions](../../../Silmaril/Logic/Halting/Theory/Connectives/Encoding/Defs.lean)

The outward OR bridge and soundness at a representing model give operational halting of some
branch. Reflection to a proved branch requires the local disjunction property at the translated
pair. With both bridge directions, this property is equivalent to reflection for the encoded OR.
Classical logic proves `a ∨ ¬a`. The two valuations of a free atom refute theoremhood of the
individual branches. For positive halting translations,
finite-witness proof production for the two branches can establish the local property by
turning the operational branch truth into a proof. [Bridge theorems](../../../Silmaril/Logic/Halting/Theory/Connectives/Encoding/Thms.lean)

## Hets-associated institutions

Each supported adapter targets the registered Lean institution at the indicated signature. A
propositional fact leaf retains the actual accepted witness. Natural deduction combines these
facts, and room corridors transport the proof certificates into the image fragment of the target
syntax. Each adapter supplies a soundness theorem, a designated model satisfying the translated
axioms, and a proof-producing witness map. [Adapters](../../../Silmaril/Logic/Halting/Hets/Thms.lean) · [Lean node registrations](../../../Silmaril/LogicGraph/Nodes/Logic/Defs.lean)

| Pinned Hets name | Registered Lean institution | Supported fragment |
| --- | --- | --- |
| Propositional | `Examples.PL.inst` | One atom per problem and its negation, with propositional natural deduction over witness facts. |
| CASL | `Examples.FOL.inst` | Many-sorted FOL at the nullary relation signature from `PLtoFOL`. |
| CASL | `Examples.UFOL.inst` | The unsorted FOL relative, with a nonempty carrier and nullary relations. |
| CommonLogic | `CommonLogic.Core.inst` | The existing many-sorted encoding of the nullary FOL fragment. The absence of operations makes its operation-typing condition vacuous. |
| Modal | `Modal.inst` | The propositional fragment at the designated world of a pointed model. |

The CASL equational registration `Examples.EQ.inst` has equations as sentences and lacks a
negation connective. It has no certified two-polarity adapter here. Full CASL, general Common
Logic and Modal proof calculi, and native Hets prover certificates are outside this profile.
Every other name in the pinned Hets inventory lacks a checked halting sentence and certificate
adapter here. The pinned inventory alone supplies names and edge metadata. [Pinned Hets inventory](../../../silmaril/logic-graph/hets.toml)

## ZFC proof search

The beaver scans the natural-number codes in order, looking for a derivation of bottom in the
repository's scoped ZFC calculus. `ProofCoding` takes a decoder into genuine closed derivation
trees and requires coverage of every such tree. `halts_iff_inconsistent` proves that some finite
fuel succeeds exactly when bottom is derivable. This is an external theorem about the scan and
ZFC derivations. [Search and coding](../../../Silmaril/Logic/Halting/ZFC/Defs.lean) · [Scoped ZFC](../../../Silmaril/Logic/SetTheory/Inductive/ZFC.lean)

`Arithmetization.internalEquivalence` constructs a ZFC derivation of the equivalence between the
closed search sentence and the existential proof predicate for bottom. Its hypotheses are open
formulas and local ZFC proof rules for scan coverage and both directions of checker correctness.
The proof uses existential introduction and elimination on the candidate code. For the negative
sentence, a ZFC derivation of nonhalting would yield a derivation of the internal consistency
sentence. The applicable instance of Löb's rule, at bottom for this same proof predicate, would
then yield a derivation of bottom. This gives conditional negative nonprovability under syntactic
consistency and the Löb hypothesis. [Internal derivation and nonprovability](../../../Silmaril/Logic/Halting/ZFC/Thms.lean) · [Second incompleteness](https://plato.stanford.edu/entries/goedel-incompleteness/#SecIncThe)

For the positive sentence, `StandardInterpretation` relates each code formula to its meaning in
the existing `ZFSet` model with von Neumann numerals. The resulting adequacy theorem and the
existing ZFC soundness theorem at that model send a hypothetical halting proof to a real successful
scan. Syntactic consistency then excludes that proof. This uses soundness for the designated
sentence as a sufficient alternative to global Σ₁ soundness. [Standard-model theorems](../../../Silmaril/Logic/Halting/ZFC/Thms.lean) · [Von Neumann numerals](../../../Silmaril/Logic/SetTheory/Nat.lean)

The scoped corollaries reuse the existing metatheoretic consistency result for exactly this
scoped derivation family, relative to Lean's `ZFSet` model. The negative corollary still requires
Löb's rule, and the positive corollary still requires standard accuracy of the code formulas.
[Scoped corollaries](../../../Silmaril/Logic/Halting/ZFC/Scoped/Thms.lean) · [Existing consistency theorem](../../../Silmaril/Logic/SetTheory/Thms.lean)

`NumericalCertificates.proofOfAcceptedCode` supplies the complementary proof direction when a
numeral formula has a ZFC existence proof and the concrete scheduling and acceptance checks
have ZFC proofs at that numeral. Existential introduction packages these local proofs into a
closed halting derivation. The certificate assumptions concern syntactic proofs and are separate
from `StandardInterpretation`, which concerns model truth. [Numerical certificates](../../../Silmaril/Logic/Halting/ZFC/Thms.lean)

### Native finite proof certificates

The executable checker takes a finite tree, an undischarged context and a scoped goal.
It checks all constructors of the native classical derivation type, all nine named ZF
schemas and the scoped choice schema. The axiom leaves check the native distinctness
and freshness side conditions and lower names through a finite partial assignment.
Quantifier rules use native weakening and capture-avoiding instantiation.
[Certificate format and checker](../../../Silmaril/Logic/Halting/ZFC/Certificates/Defs.lean)

`check_complete` recovers every native derivation object exactly from some certificate.
`exists_checkRefutation_iff` says that an accepted closed certificate of bottom exists
exactly when the scoped theory derives bottom.
[Certificate theorems and scan adapter](../../../Silmaril/Logic/Halting/ZFC/Certificates/Thms.lean)

### Natural codes and the abstract refutation scan

`certificateCodec n` round-trips certificates at every scope size. The scoped and named
formulas, names, partial assignments, and schema and axiom payloads have their own
decode-after-encode laws. Tagged syntax nodes use `32 * payload + tag`, with the tag
starting at one in each syntactic category and multi-field payloads paired to the right.
Variable indices must fit their scope and assignment list lengths must match the name count.
In recursive syntax, paired child codes lie below their enclosing tagged code, which
makes the outer input code a sufficient recursion bound.
[Natural code format](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Defs.lean) · [Round-trip theorems](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Thms.lean)

`Godel.coding` supplies the concrete decoder to the existing natural-number scan.
Lean proves `(computation Godel.coding).Halts () ↔ Provable .bot` without premises.
The decoder and per-candidate check run as Lean functions. Mathlib `Primrec` results
cover tag and payload extraction, numerical indices with a varying scope, and
list-form assignment decoding and length checking at a fixed scope.
[Scan and halting theorem](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Thms.lean) · [Primitive recursive operations](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Effective/Thms.lean)

The numeric formula validator computes the least acceptable scope from the raw code.
Its Boolean test is primitive recursive uniformly in the scope and agrees with
`decodeFormula` on all inputs, including malformed codes. The numeric hypothesis
and equality reflexivity tests are primitive recursive and match the corresponding
native rules on encoded contexts and goals. Reflexivity also checks the raw term index.
[Formula validation](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Effective/Formula/Thms.lean) · [Leaf rules](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Effective/Leaf/Thms.lean)

Raw-code substitution, renaming, weakening and instantiation are primitive recursive.
Because the native language has only variable terms, a finite list of variable images
represents simultaneous substitution. Under a binder, the numeric operation fixes index
zero and shifts the images. The agreement theorems cover every code accepted by the
native formula decoder and establish scoping preservation for bounded images.
[Numeric substitution and weakening](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Effective/Substitution/Thms.lean)

The numeric rule functions compute the local conclusion checks and premise codes for
`allI`, `allE`, `exI`, `exE` and `eqSub` on encoded native inputs. For `allE` and `eqSub`,
the exact acceptance equations combine the numeric conclusion test with the native
premise checks.
[Binding-rule premises](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Effective/BindingRules/Thms.lean)

The numeric axiom validator covers all nine ZF schemas and choice. Named analysis checks
the grammar and name bounds, records every syntactic occurrence including binders, and
lowers through a partial assignment with shadowing. The schema checks enforce the native
distinctness and separation freshness conditions. The assignment decoder checks the exact
length and bounds of every present index. Choice uses raw substitution into the native
choice body. The leaf acceptance theorem holds for every raw goal and axiom payload,
including malformed encodings. Named analysis, schema dispatch, assignment decoding,
the choice computation and the complete leaf test have Mathlib `Primrec` proofs.
[Named analysis](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Effective/Named/Thms.lean) · [Axiom validation](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Effective/Axiom/Thms.lean)

### Computability of the exact check

`checkStep` reads one raw certificate node, checks the local rule together with every
annotation the native decoder reads at that node, and returns the premise queries. A query
holds the scope size, the certificate code, the encoded context and the encoded goal. Each
premise has a smaller certificate code, so `Primrec.nat_omega_rec'` makes the recursive
`checkQuery` primitive recursive. `checkQuery_decode` states exact agreement with decoding
followed by the native checker for every raw code and every native context and goal. This
covers malformed syntax, out-of-scope indices, failed distinctness and freshness conditions,
and shadowed names. At the closed goal bottom it gives `coding_check_primrec` and
`coding_check_computable : Computable (fun code : Nat => Godel.coding.check code)`.
[Numeric checker](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Effective/Checker/Defs.lean) · [Agreement and computability](../../../Silmaril/Logic/Halting/ZFC/Certificates/Godel/Effective/Checker/Thms.lean)

`refutationSearch` minimizes the exact closed refutation check. Its domain is native
refutability. `partrec_refutationSearch` proves it partial recursive without premises, and
`exists_blankStart_iff_refutable` uses #6097 to prove that some typed blank-start table
halts exactly when native scoped ZFC derives bottom.
[Minimization and table theorems](../../../Silmaril/Computability/BusyBeaver/ZFC/Thms.lean) · [Uniform Partrec reduction](../../../Silmaril/Computability/BusyBeaver/Uniform/Thms.lean) · [PR #6097](https://github.com/hiloopai/silmaril-lean/pull/6097)

Explicit codes for the arithmetic, the `32 * payload + tag` framing, zero tests and
minimization have proved evaluation lemmas. `strongRec` gives course-of-values recursion
over a stack of earlier results. With it, `ScopeCode.requiredScope` and
`ScopeCode.wellScoped` are explicit codes that agree with `requiredScope` and
`formulaWellScoped` on every raw code. Because pairing squares its arguments, these stacks
grow doubly exponentially, so evaluating the codes is feasible only on tiny inputs.
`treeRec` covers recursion whose parameters change at each call, as in substitution,
named analysis and the checker. It runs a stack machine on encoded work and value stacks
and finds the halting time by minimization. `treeRec_eval` proves that it computes `f`
from `f q = comb q ((kids q).map f)`, a measure that decreases on children, and codes
for the push and pop steps. `SubstCode.subst` instantiates it for raw-code substitution:
`subst_eval` agrees with `substCode` for every raw code and every list of images.
List codes for lookup, dropping and incrementing support the binder case. A list fold,
reversal and ranges give `weaken`, `instantiate` and `weakenContext`, which agree with
`weakenCode`, `instantiateCode` and `weakenContext`. `RuleCode` gives explicit codes for
the hypothesis and reflexivity tests and the five binding-rule premise functions. They
agree with the numeric checks on all inputs. `CheckerCode` assembles them. Given an
`AxiomLeafCode` (a concrete code for `checkAxiomCode`), `step` agrees with `checkStep`,
`checker` (a `treeRec` instance) agrees with `checkQuery`, and
`AxiomLeafCode.toRefutationTest` is a `RefutationTestCode`, so its `searchTable` halts
exactly when native scoped ZFC derives bottom. `NamedCode.summarize`, another
`treeRec` instance, agrees with `summarizeNamed`. The remaining data is one value of
`AxiomLeafCode`. `LeafCode.choiceGoal` and `LeafCode.decodeAssignment` agree with
`choiceGoalCode` and `decodeRawAssignment`. The choice body's code, about `2 ^ 284`, enters
as `binConst`, a constant built from binary digits. `SchemaCode.schema`, `axiomGoal` and
`axiomTest` agree with `namedSchemaCode`, `axiomGoalCode` and `checkAxiomCode` on all raw
inputs. `SchemaCode.axiomLeaf` is therefore a closed `AxiomLeafCode`.
`refutationSearchCode` is a concrete `Nat.Partrec.Code` with
`refutationSearchCode_eval : refutationSearchCode.eval 0 = refutationSearch 0`.
`refutationTable` is the concrete table compiled by #6146, with
`refutationTable_halts : refutationTable.Halts ↔ Provable .bot`. Neither definition uses
choice.
[Explicit codes](../../../Silmaril/Computability/BusyBeaver/Partrec/Explicit/Thms.lean) · [Scope code](../../../Silmaril/Computability/BusyBeaver/ZFC/Code/Scope/Thms.lean) · [Tree recursion](../../../Silmaril/Computability/BusyBeaver/Partrec/Explicit/Tree/Thms.lean) · [Substitution code](../../../Silmaril/Computability/BusyBeaver/ZFC/Code/Subst/Thms.lean) · [Rule codes](../../../Silmaril/Computability/BusyBeaver/ZFC/Code/Rules/Thms.lean) · [Checker code](../../../Silmaril/Computability/BusyBeaver/ZFC/Code/Checker/Thms.lean) · [Named analysis code](../../../Silmaril/Computability/BusyBeaver/ZFC/Code/Named/Thms.lean) · [Leaf codes](../../../Silmaril/Computability/BusyBeaver/ZFC/Code/Leaf/Thms.lean) · [Closed search code and table](../../../Silmaril/Computability/BusyBeaver/ZFC/Code/Schema/Thms.lean) · [Search code and table](../../../Silmaril/Computability/BusyBeaver/ZFC/Code/Thms.lean)

`refutationTable_not_halts` follows from the Lean consistency proof of scoped ZFC in `ZFSet`.
`refutationTable_runs` states the same fact as a finite trace property: every blank-start
run prefix succeeds. That trace predicate is primitive recursive
(`refutationTable_trace_prim`), and `computation_halts_iff_table` ties the halting-room scan
to the table. The provability facts stated through `Arithmetization` remain conditional.
`standard_haltingSentence_iff`, `not_provable_haltingSentence` and
`not_provable_nonhaltingSentence` take an `Arithmetization` with a standard interpretation, or the Löb rule, as a hypothesis. No
`Arithmetization` is constructed. The halting-room theory, institution and Hets adapters do
not cover this ZFC scan.
[Provability facts](../../../Silmaril/Computability/BusyBeaver/ZFC/Code/Provability/Thms.lean)

### Native halting sentences for tables

The native halting sentence is a closed sentence of the scoped membership language, built
in three layers:

- **Bounded traces.** `Trace.reach R F k` unfolds `k` steps of an arbitrary local transition
  formula `R` and is sound and complete in every membership structure.
  [Bounded traces](../../../Silmaril/Logic/SetTheory/Trace/Thms.lean)
- **Membership formulas.** Pure membership formulas define `ZFSet.omega` (`isOmegaAt`), the
  numerals (`isNatAt`), Kuratowski pairs (`isPairAt`) and graph entries (`isEntryAt`)
  exactly in `ZFSet`. [ω and pairs](../../../Silmaril/Logic/SetTheory/Coding/Thms.lean)
- **Finite trace sentence.** `Trace.Graph.graphTrace I R F` quantifies `k ∈ ω` and a graph
  indexed by `0, …, k` inside the sentence. `holds_graphTrace` proves that it holds in
  `ZFSet` exactly when some finite run exists.
  [Graph traces](../../../Silmaril/Logic/SetTheory/Trace/Graph/Thms.lean)

`Native.haltingSentence p` instantiates `graphTrace` for any `TableCode p`.

- **Encoding.** Configurations are nested Kuratowski pairs. Symbols and states are
  numerals, and each stack is a chain of pairs ending in `∅`.
- **Step formula.** `stepFormula p` is a finite disjunction with one clause per in-range
  defined entry. Each clause uses the already reduced written symbol and target state. It
  either takes apart the stack the head moves onto or finds `∅` there and reads `0`.
- **Construction.** The formula is a symbolic Lean definition of `p`. No run or rendering of
  the table is needed.
- **Exactness.** `eval_stepFormula` relates valid encoded configurations exactly as `p.step`
  does. Every configuration reached from the blank start is valid (`valid_runFrom`).
- **Main theorem.** `holds_haltingSentence p` states that the sentence is true in `ZFSet` iff
  `p.Halts`. [Native halting sentence](../../../Silmaril/Computability/BusyBeaver/ZFC/Native/Thms.lean)

For the compiled refutation table, the provability results run in one direction only:

- `halts_of_provable`: a scoped ZFC proof of `haltingSentence p` implies `p.Halts`, by
  soundness of scoped ZFC in `ZFSet`.
- `provable_bot_of_provable_haltingSentence_refutationTable`: composing this with the exact
  search theorem `refutationTable_halts` turns a native proof that `refutationTable` halts
  into a native refutation `Provable .bot`. The proof is not ex falso from the consistency
  theorem.
- `not_provable_haltingSentence_refutationTable`: with `refutationTable_not_halts`, scoped
  ZFC does not prove the native halting sentence.

Limits of these results:

- **Not Wade.** `refutationTable` is the table compiled from this repository's certificate
  checker, not a published Wade table, and no equivalence with Wade's machines is claimed.
- **Non-halting.** Nothing here asserts that scoped ZFC fails to prove
  `¬ haltingSentence refutationTable`. That would need the Löb rule for a native proof
  predicate, which is not yet represented.
- **Standard model only.** The equivalence with halting is a statement about the `ZFSet`
  model. It is not a ZFC derivation that the formulas represent the table, and it does not
  instantiate the `Arithmetization` interface above.

The search code has about `7.8 * 10^7` constructor nodes when its tree is expanded. A
`binConst` that duplicated its halved constant had made the choice constant alone about
`2^285` nodes, and an `ifZero` that duplicated its test multiplied the size at every
nesting level. Both now compute each subterm once. Mathlib's `encodeCode` numeral of any
nontrivial code grows doubly exponentially with nesting depth, so the table should be
rendered from the code tree, not from that numeral. `#6146` runs the code on argument zero,
so the table needs no unary input. Its size comes from the code tree itself.

These results differ in what they provide:

- **Existential table.** The table theorem is a Lean existence statement. It names no
  table and gives no state count.
- **Explicit table.** `refutationTable` is a computable Lean term. #6146 builds it from
  `refutationSearchCode`, the minimization of the closed `RefutationTestCode` value
  `SchemaCode.refutationTest`. The `Primrec` proofs above are propositions, so the code is
  written out separately as data. Its bytes have not been materialized: evaluating the
  table, or the code's numeral, did not finish within several minutes, and no state count
  is known.
- **Published Wade table.** The Wade ZF549 and ZF192 fixtures implement a different proof
  checker. No theorem relates their halting to this certificate coding.
- **Internal arithmetization.** Effectiveness of the check is a fact in Lean's metatheory.
  It supplies no ZFC formula and no ZFC derivation.

Internal arithmetization still needs concrete open formulas with the local ZFC proofs,
the standard-model interpretation, and the derivability conditions and diagonalization
for the Löb argument. [Scoped interfaces](../../../Silmaril/Logic/Halting/ZFC/Defs.lean)
