# Milawa Level 1 appeal replay

The opt-in `SilmarilMilawa` library models a first-order fragment of Jared Davis’s Milawa
checker and checks the first two VERIFY events in a publicly mirrored inline proof stream.
The Lean checker reads both original appeals, including the subappeals and substitutions.
It adds a theorem to the context only after its appeal checks and its conclusion equals
the event’s announced formula. The second appeal uses the theorem established by the first.
The optional history driver also checks sequential Level 1 event admission.

## Pins and licenses

Davis identifies ACL2 Community Books as the Milawa distribution. The implementation
reference is ACL2 8.7 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`, with Milawa
subtree `05786ceeeedbc184ce6327a949c2787fd19148fa`. The observed commit archive is
248,590,797 bytes with SHA-256
`6e969759acc037bdcb07598179760df85a43308f074a45ef98e2dffb95385a77`.
Use the commit and subtree to identify source independently of GitHub’s generated archive.
The [replay manifest](../../tools/milawa/sources.json) pins the simplified checker source,
the public `100.events` mirror at commit `2e0928f66a86e87acf352fe77dd608de89e19017`,
and the exact first 2,622 bytes of that mirror by byte count and SHA-256. The mirror’s byte
identity with Davis’s historical download has not been established.
[Davis’s project page](https://www.kookamara.com/jared/milawa/) · [ACL2 source][tree] ·
[Archive](https://codeload.github.com/acl2/acl2/tar.gz/bc6f4f49e81a0711214a8d91f0d06e0e084d2204) ·
[Archived event format and corpus notes][archive]

| Source | License and treatment |
| --- | --- |
| ACL2 8.7 Milawa `milawa.lsp`, `milawa2.lsp` and referenced logic and level books | Kookamara LLC MIT/X11-style grant in file headers. The Lean transcription of the arities, axioms and checked rule shapes carries the [Milawa notice](../../NOTICES/Milawa). [Checker notice][license] · [Logic book notice][proofp] |
| Other ACL2 files | ACL2’s BSD-3-Clause-style root license expressly excludes a blanket grant to Community Books. Individual books may refer back to it, as `compact-print.lisp` does, or carry separate terms. [ACL2 license][acl2-license] · [Example book][compact] |
| Historical HOL4 kernel and Jitawa | The pinned HOL4 `core.lisp` has an explicit GPL-2.0-or-later notice. The standalone 2012-02-13 Jitawa zip has no license file. These artifacts are external references and have no role in this replay. [HOL4 kernel notice][gpl] · [Jitawa release page][jitawa] |
| Mirrored event bytes and historical full corpus | The mirror has no redistribution notice. The wrapper fetches and verifies the mirror in a temporary directory. The full and first-switch corpus have no verified public byte pin here. [Public mirror][mirror] · [Archived author notes][archive] |

The logic and system are described in Chapters 2–4 of Davis’s dissertation. The later
machine-code theorem concerns a separate kernel and execution model.
[Dissertation][thesis] · [Davis and Myreen’s soundness paper][paper]

## Checked fragment

- **Objects and syntax.** The object carrier has symbols, natural numbers and conses, with
  `NIL` as the list terminator and `T` a distinct symbol. The term layer supports variables,
  quoted objects, named applications, and applied lambdas. Bare `NIL` and `T` are invalid
  as variables. The formula layer has `PEQUAL*`, `PNOT*` and `POR*`. Untranslated surface
  macros are outside the profile. The restricted reader uses the existing Common Lisp lexer and dotted-list
  grammar with numeric label definition and backreference tokens. A label is available only
  after its value has been read. Undefined, self-referential and duplicate labels fail.
  Qualified names, strings, characters, floats, vectors, non-natural values and other hash
  dispatch forms are rejected. [Term syntax][terms] · [Formula syntax][formulas] ·
  [Standalone label reader][labels]
- **Appeals.** The decoder reads a method, conclusion, ordered subappeals and optional
  extras. Absent subappeals and extras have the source `NIL` meaning. Instantiation and
  induction accept method-specific extras. Proper alists of dotted bindings use
  first-match lookup and simultaneous substitution. Every conclusion is checked for arities. Unknown methods,
  malformed tuples and improper argument, binding or subproof lists fail.
  [Appeal layout][appeals] · [Substitution][substitution] · [Inference dispatch][dispatch]
- **Initial theory.** `prefixContext` contains the 15 initial arities, of which 12 belong
  to the source primitive whitelist. It transcribes the three initial axioms used here
  (reflexivity, equality and `T ≠ NIL`) from the source list of 56. The remaining 53
  formulas, including the four initial defining equations, are modeled in the separate
  [full initial theory](#validity-of-the-full-initial-theory).
  `prefixContext_valid` proves the three formulas true in the object semantics for
  every interpretation of the named functions. Before replay, Lean reads the literal
  arity lists and first three axioms from the pinned source and checks exact equality
  with these entries. [Primitive table][primitives] ·
  [Initial arities and selected axioms][initial] · [Complete source list][axioms]
- **Soundness.** `Formula.Valid` means satisfaction under every valuation. Its definition
  evaluates terms with a supplied function interpretation and gives the three formula
  constructors their ordinary logical meanings. `Appeal.check_sound` proves tree checking
  preserves this validity in every interpretation that satisfies the context. If the
  context explicitly enables base evaluation, soundness also requires
  `Interpretation.BaseCompatible`. If the context explicitly enables induction, soundness
  requires `Interpretation.OrdinalCompatible`.
  `VerifyEvent.apply_sound` proves both validity of the announced formula and preservation of
  context validity. Neither statement depends on the wire parser or the host wrapper.
  The Lean checker is a supported-fragment implementation. No equivalence with either
  Lisp checker is claimed.

| Base method | Coverage |
| --- | --- |
| axiom, theorem | Exact formula membership and no premises or extras |
| propositional-schema | `¬A ∨ A` with no premises or extras |
| expansion | `B` gives `A ∨ B` |
| contraction | `A ∨ A` gives `A` |
| associativity | `A ∨ (B ∨ C)` gives `(A ∨ B) ∨ C` |
| cut | Ordered `A ∨ B`, `¬A ∨ C` give `B ∨ C` |
| instantiation | One premise and an optional substitution. The conclusion must be its exact simultaneous instance. |
| functional-equality | An ordered right spine of negated equalities followed by equality of two applications of the same function. The ordered left and right hypothesis terms must exactly match the two argument lists. Zero arguments need no hypotheses. No subappeals or extras. [Source rule][functional-equality] |
| base-eval | Explicit context opt-in. A whitelisted application to immediate quoted objects must have the primitive and active world arity and equal the computed quoted result. No subappeals or extras. [Source rule][base-eval] |
| beta-reduction | Exact equality between a guarded applied lambda and its body after one simultaneous substitution of actuals for formals. The rule checks both sides and requires empty subappeals and extras. [Source rule][beta-rule] |
| induction | Explicit context opt-in. Checks the exact basis, case, ordinal and decrease formulas against recursively checked subappeal conclusions. [Source rule][standalone-induction] |
| skip | Rejected. This is an ACL2 host-model method and is omitted by the standalone export. |
| Other methods | Rejected, including later-level methods and wrapper appeals |

The first appeal has 21 distinct subgraph nodes and uses seven supported methods. The second
has 32 and adds theorem lookup. These are counts by shared cons identity in the reference
reader, including the root. The checker has cases for all 12 standalone dispatch methods in its proper-list,
translated-term profile. Both original appeals use the same replay context, with base evaluation
and induction disabled.
The original two-appeal command uses a VERIFY-only reader and stops before event 3.
The separate history command checks DEFINE and SKOLEM as well.
[First proof builder][first] · [Second proof builder][second] · [Standalone event dispatch][events]

### Primitive evaluation and trust

The evaluator uses the source whitelist of twelve names, independent of extensions to the
active arity table. The table and evaluator share one specification. Arithmetic completes
non-naturals to zero and subtracts with saturation. Selectors return `NIL` on atoms. Only
`NIL` is false in `IF`. Symbol comparison fixes non-symbols to `NIL` and compares names
lexicographically by character code, the order exercised by the SBCL reference runs.
`baseValue_isSome_iff` proves the exact domain in terms of whitelist membership and the
primitive arity of the immediate quoted arguments. The appeal checker separately checks the
active arity table. [Whitelist and evaluator][base-eval] · [Standalone primitive definitions][primitive-objects]

`Interpretation.BaseCompatible` requires equality of the primitive function assignments
with their specified object operations for every argument tuple at the declared arity.
`baseValue_sound` proves that this condition transfers a computed value to the independent
term evaluation semantics. `baseInterpretation_compatible` supplies a model with arbitrary
fallback operations. Functional equality only uses congruence of function application and
does not need primitive compatibility. The default `prefixContext` leaves base evaluation
disabled and retains the same arities and three axioms. [Functional equality source][functional-equality]

The oracle is the original standalone Common Lisp checker. It uses unbounded natural addition
on the Milawa object universe. The simplified `milawa2.lsp` host wrapper errors on sums at
or above `2^30`, so the comparison makes no claim about that runtime’s overflow behavior or
other hosts’ symbol orders. It uses no executable ACL2 state or host attachments.
[Original arithmetic][primitive-objects] · [Simplified overflow guard][simplified-overflow]

### Applied lambdas and beta reduction

The source object has shape `((lambda (x₁ … xₙ) body) actual₁ … actualₙ)`. The reader
requires a three-element lambda head, proper formal and actual lists, distinct variable
formals, equal formal and actual counts, and a body closed over those formals. The checker
also enforces these guards on directly constructed Lean terms. It checks the active arity
table recursively in the body and all actuals, including unused ones. A nested lambda
contributes only the free variables of its actuals to the enclosing body’s closure check.
Its own body must close over its own formals. [Standalone syntax and free variables][standalone-lambda] ·
[Arity checking][lambda-arities]

Source substitution preserves each nested lambda’s formal list and body and substitutes
simultaneously in its actuals. Evaluation computes the actuals in the caller’s valuation
and evaluates the body in a fresh valuation of those formal/actual bindings.
`Term.eval_substitute` proves agreement with evaluating the replacements in the caller.
`Term.eval_beta` proves agreement of the checked substitution with local evaluation using
the source binder guard. The beta rule compares the exact substituted term. Alpha conversion
and further reduction do not supply that equality. [Standalone substitution][lambda-substitution] ·
[Standalone beta rule][standalone-beta] · [HOL4 model of binding and evaluation][lambda-semantics]

### Induction

The standalone `INDUCTION` appeal carries `(measure cases substitutions-by-case)` in its
extras. The case list and outer substitution list must have equal lengths. For conclusion
`F`, case formulas `qᵢ`, measure `m`, and each substitution `σᵢⱼ` for that case, the
already checked subappeal conclusions must contain these exact formulas:

| Source obligation | Formula |
| --- | --- |
| Basis | Right-associated disjunction of `F, q₁, …, qₙ`, with a singleton read as its element |
| Induction step for each case | Right-associated disjunction of `F, ¬qᵢ, ¬(F[σᵢ₁]), …` |
| Ordinal | `ORDP(m) = T` |
| Decrease for every case/substitution pair | `¬qᵢ ∨ ORD<(m[σᵢⱼ], m) = T` |

The source uses membership and subset checks on conclusions. Case and substitution order
are significant within the generated disjunctions. The order of subappeals, duplicates and
additional checked subappeals do not change obligation matching. The typed extras pair each
case with exactly one substitution list. At the wire boundary, an improper list or non-`NIL`
atomic terminator is outside the profile even where the standalone list predicates
accept it. The checker requires the active arities on the result and all premise conclusions.
The extras themselves use the syntax guards, as in the source.
[Standalone induction rule and constructors][standalone-induction] ·
[Source list guards][standalone-sigmas] · [Source disjunction][disjoin]

`InductionData.valid_of_obligations` assumes validity of the four checked obligation
families and well-foundedness of the interpretation’s `ORD<` restricted to values on
which its `ORDP` returns `T`. The ordinal premise puts every evaluation of the measure
in that domain. Substitution soundness transfers each active decrease to a smaller
valuation. Well-founded induction gives the hypotheses at those valuations, and the
basis and case formulas give the result. An identity substitution in an active case
cannot satisfy its decrease in a compatible model. The fixture with a supplied
self-decrease exercises syntactic membership under an inconsistent theory, which fails
the soundness theorem’s context-validity premise.

`Object.ordp` and `Object.ordLess` follow the standalone equations, including total
comparison on other objects. `Object.ordp_eq_ordinalEncoding` checks recognition on
every object against the Lean ACL2 ordinal encoding.
`Object.ordLess_eq_ordinalEncoding` checks comparison on recognized operands, including
nested exponents, coefficients and remainders. This transports the existing
Mathlib-backed well-founded order to every recognized Milawa value.
`Interpretation.OrdinalCompatible` requires the interpretation’s two function
assignments at their respective arities to return the corresponding object truth
values. Lean derives well-foundedness from that agreement and checks that installing
these operations preserves compatibility with base evaluation. The `RANK` calculation used
to terminate the executable comparator counts conses. The induction theorem uses the
ordinal order on measure values. `ORDP`, `ORD<` and `RANK` are outside the base-evaluation
whitelist, and the replay context still has no ordinal equations.
[Standalone ORD functions][standalone-ord] · [Ordinal definitions][ordinal-definitions] ·
[Initial equations][ordinal-initial] · [Lean ACL2 ordinal order][acl2-ord] ·
[Independent HOL4 well-foundedness proof][ordinal-wf]

The hash-verified 100-event mirror contains 90 `VERIFY` events and 10 `DEFINE` events.
None of the checked proof trees in that mirror contains an `INDUCTION` node.
The differential fixtures use authored appeal trees and explicit synthetic contexts.
[Mirror][mirror]

## Validity of the full initial theory

`InitialTheory.context_valid` proves all 56 initial formulas in the same object and
term semantics used by Level 1 soundness. The model takes arbitrary assignments to
calls outside the seed signatures. `InitialTheory.base_compatible` and
`InitialTheory.ordinal_compatible` supply the enabled rule premises for this model,
including well-foundedness on values recognized by its `ORDP` via the existing ordinal
theorem. The 15 active arities cover the 12 base primitives, `RANK`, `ORDP` and
`ORD<`. The seed already contains the `NOT` equation and interprets the unary call.
The source adds its arity at the first DEFINE, event 3. The proof checker applies
the active arity table to every conclusion. [Initial arities][initial] ·
[Initial clauses and equations][axioms] · [Model and table][seed-defs] · [Validity theorem][seed-thms]

The [source audit](#reproduce) verifies the 78,012-byte `milawa2.lsp` against
SHA-256 `0a1b7b652d001c1ea165fd0654f56c1e32542c1e42631bff9ec9bfc40ac03431`
before decoding. It compares all 15 ordered arities, the empty theorem table, the
two rule flags and all 56 ordered formulas structurally with the proved context.
The comparison exercises the existing admission decoder. It retains the exact
left and right operands, guards, disjunction nesting and surface translation,
including the final `IF T … NIL` in the `ORD<` equation.

| Seed entries | Behavior validated in the object model |
| --- | --- |
| 1–7 | Logical equality and congruence of equality. `EQUAL` returns `T` or `NIL`. `IF` chooses the else value exactly for `NIL`. |
| 8–14 | Pair construction, recognition and projection. `CAR` and `CDR` return `NIL` for atoms. |
| 15–22 | Symbol recognition and lexicographic symbol-name order. Nonsymbol operands use the name of `NIL`. |
| 23–26 and 52 | Naturals, symbols and conses form an exhaustive, disjoint carrier. `NIL` and `T` are distinct symbols. |
| 27–51 | Nonnaturals contribute zero to `+`, `-` and `<`. Addition is unbounded and subtraction saturates at zero. The guarded laws, including `equal-of-minus-property`, hold for arbitrary objects. |
| 53–56 | `NOT` recognizes `NIL`. `RANK` counts cons nodes. `ORD<` puts atoms before conses, compares atoms by completed natural order, and compares conses by exponent, coefficient and tail. `ORDP` recognizes naturals and canonical cons notation with positive coefficients, nonzero ordinal exponents, ordinal tails and strictly descending exponents. Both ORD equations hold for malformed ordinal objects too. |

The standalone Common Lisp reader admits nonnegative integers and symbols interned as
the same object through the Milawa package. The model uses Lean naturals, one
string name per symbol, and finite pair trees. Symbol ordering uses Lean characters
in lexicographic order. Correspondence with arbitrary Lisp packages or host
collation is outside this result. In the standalone runtime, `NATP` uses
`integerp` on the accepted carrier and addition is unbounded. The simplified
`milawa2.lsp` raises an error for sums at or above `2^30`. Lean evaluates term arguments to total values, including both
branch terms of `IF`. The host evaluates only the selected
`IF` branch. The equations therefore establish logical validity without a host
execution or error correspondence theorem. [Standalone object guard][object-guard] ·
[Standalone primitives][primitive-objects] · [Overflow guard][simplified-overflow] ·
[Standalone equations][standalone-ord]

Later events also need interpretation extensions. The [DEFINE model extension](#conservative-define-extensions)
covers fresh nonrecursive functions and a guarded recursive fragment.
[The SKOLEM model extension](#conservative-skolem-extension) handles a fresh witness
by classical choice in the proof. [DEFINE][define-event] · [SKOLEM][skolem-event]

## Sequential Level 1 admission

The history driver reads the pinned `milawa2.lsp` arity tables, the 52 literal initial
axioms and four initial defining equations, and the 158 protected runtime entries.
The seed has 15 arities and an empty theorem table. Lean projects the literal source
data and translates the four equation bodies. The source Lisp and its runtime
definitions are inert input. The standalone model above validates this seed. The
general admission theorem takes prior context validity explicitly.
[Seed arities and axioms][initial] · [Source runtime table][runtime-table]

- **VERIFY** checks the announced formula and conclusion against the active arities
  and previously checked state. Theorems are keyed by exact formula membership.
- **DEFINE** translates the raw body and measure, checks distinct variable formals,
  closure and arities, and grants the new arity during its termination checks. The
  old axiom and theorem tables remain the premises for each supplied termination appeal.
  The checker traverses the body in source order, recording the original arguments and
  enclosing `IF` tests, including substitution of lambda actuals. Recursive definitions
  require the ordinal proof followed by the exact ordered decrease proofs. A body with
  no recursive calls requires an empty proof list. Successful admission adds the exact
  equation and records the raw protected definition. Event 3 can add the arity of
  `NOT` because its raw formals and body match the preinstalled implementation.
- **SKOLEM** checks the body using the prior arities and protects the exact source
  witness stub. It adds the source formula saying that if the body holds at some
  bound value, it holds at the value returned by the witness function. The event
  carries no appeal list. It has the same closure, distinctness and freshness discipline.
  [Surface translation][surface-translation] · [Termination obligations][termination] ·
  [DEFINE][define-event] · [SKOLEM][skolem-event]

`DefineEvent.obligations_valid` proves validity of the checked termination
formulas under a valid prior context and the compatible base and ordinal semantics.
`Event.admit_valid` proves preservation in an interpretation of the prior context
that realizes the assigned operation. For DEFINE, the interpretation’s function
must evaluate to the body in its formal-argument valuation. For SKOLEM, the chosen
value must make the body non-NIL whenever a witness exists for those arguments.
The linkage conditions refer to the interpreting functions and the source bodies.
Constructing these operations is a separate proof obligation. The next section
constructs two classes of DEFINE assignments.

The `--admission` path checked all 100 available events in the pinned inline mirror.
It admitted 10 definitions and checked 90 VERIFYs, reaching 25 arities, 65 axioms
including defining equations, and 90 theorems. The reconstruction path takes a local
`Proofs/` tree and pins the stage indexes and each used proof file using the manifest
at #5772. It reads the original commands, uses a new label scope for every proof file,
and projects the command the same way as the inline exporter, which removes the
standalone inlining hint. A missing file, digest mismatch or checker failure stops the
prefix. The report identifies the first blocked event and its command and proof hashes
when those records are available. SWITCH belongs to the separate transition work.
[Reconstruction and byte inventory][construction] · [Inline export][export]

Successful reconstructed admission reports the checked VERIFY and termination appeal roots,
the final table sizes, and two SHA-256 fingerprints. `milawa-level1-state-v1` hashes
compact UTF-8 JSON arrays with one LF after each row. Its header records the two enabled
rule flags. The subsequent rows record the arity table, axioms, theorems and protected
runtime entries in stored order. Formula, term and object constructors have explicit tags.
`milawa-level1-theorems-v1` hashes the header `["milawa-level1-theorems-v1"]` followed by
LF and the same theorem rows in the same order. The wrapper hashes the write-only
receipt in its temporary workspace after the checker succeeds. Replay starts at event 1
with the pinned initial theory on every invocation.

The reconstructed replay checked events 1–4,611 under Level 1, consuming 4,610 pinned
proof files with 1,765,651,318 proof bytes. It accepted 4,189 VERIFYs, 421 DEFINEs
and one SKOLEM. There were 539 termination appeal roots across 222 proof-bearing
DEFINEs. The trace reports an induction subappeal in 1,582 events.
The final context has 437 arities, 477 axioms, 4,185 distinct theorems and 475
protected runtime entries. The two full runs had identical acceptance traces.
The 350-event command below is a smaller reproduction from the same seed.
The ordered pre-switch commands hash to
`8194002637ee2009d8cbe7f0e1eff3d8d562d0ab1d1a1f21d2d5f2c879e09ea8`.
The individual command digests include the original trailing newline.

| Event | Command SHA-256 | Proof file and SHA-256 |
| --- | --- | --- |
| 306 VERIFY `BOOLEANP-OF-ORD<` | `a6fe63ab9001fdccbe3a90635ded75a87a213c9e59ce29a717de75b4a624c393` | `Proofs/utilities/thm-booleanp-of-ord_lt_.proof` · `2b58405b66b7eed329d598263b08f5039e75c6d5db13767a2c80e18ec456fbe8` |
| 316 DEFINE `LEN` | `c1a3976d9d854f6a96d1d258527738ed783b7e6fe72ee724862dbdb7c2a68bb3` | `Proofs/utilities/admit-len.proofs` · `f8b83af0292596f952ac1b93ed1fed4aedf5f3e97aba96336461faca66830382` |
| 3310 SKOLEM `LOGIC.PROVABLE-WITNESS` | `db5efac14f6d497c22d77e22999e2a70601231adf603a6e471f651306fe69314` | — |
| 4611 VERIFY `INSTALL-NEW-PROOFP-LEVEL2.PROOFP` | `69809fd2e0ca8101e829e83ed44fb0a3aec93e3a886607cbf95adea3631f6c6c` | `Proofs/level2/thm-install-new-proofp-level2.proofp.proof` · `94113ba55a2b4af07445de8c2e53e3f1a2ee082e5a16cb7fa9d0ea4899215448` |

| Final fingerprint | SHA-256 |
| --- | --- |
| State | `8b6ccb602d26b59b250fa1397d91b4d2885d71d7c30133c8bcec34ca70ddab87` |
| Theorems | `abfbceaed03877d51418d6359f6dacd9ce486e121a360bd278e4677b46ee8e66` |

## Conservative DEFINE extensions

`DefineEvent.admit_fresh_nonrecursive` takes a valid prior model and a successful
`DefineEvent.admit`. The profile checks that the new name is absent from the prior
arity table, base whitelist, ordinal names, both prior formula tables and the
translated body. A protected runtime entry may already exist when the declaration
matches its exact registered formals and raw body. It remains subject to source
admission. The formula scan also follows calls
inside lambda bodies and actuals. It is necessary because stored formulas can
refer to inactive names, as the seed's `NOT` equation does. The original checker
still validates the raw translation, closure, syntax, arities and termination
appeals. [Extension theorems][define-extension] · [DEFINE source][define-event]

The constructed interpretation evaluates the body under the old interpretation
with formals bound to its argument values. Lean proves that it realizes the
body under the updated interpretation and validates the exact source equation.
Admission prepends precisely the new signature. All other calls retain their
values, including calls of other arities to the new name. Every formula in the
old signature has identical truth at each valuation, as do all stored axioms
and theorems under the profile. The 12 base primitives and both ordinal
operations keep their assignments, so the corresponding compatibility and
well-foundedness results still apply. [Definition and guard][define-extension-defs] ·
[Extension theorems][define-extension]

The opt-in modeled prefix checks the decoded seed against the proved seed and
carries a Lean proof of the model invariant through each successful admission.
An admitted DEFINE whose equation already belongs to the old axiom table can
retain the old model. The first 78 records of the pinned inline mirror exercise
that case for `NOT` at event 3 and construct new interpretations of `IFF` at event
5 and `IMPLIES` at event 77, with their following VERIFYs. The final prefix
has 18 arities, 58 axioms and 75 theorems. This driver ends at the requested
record and rejects unsupported model extensions. [Mirror][mirror]

### The original LEN equation

The [Utilities definition][len-source] and [reconstruction manifest][construction]
identify event 316. Its 103-byte command has SHA-256
`c1a3976d9d854f6a96d1d258527738ed783b7e6fe72ee724862dbdb7c2a68bb3`, including
the trailing newline. The shape fixture decodes its exact header. The two
ordered obligations computed for the original body and `(RANK X)` measure are

```lisp
(pequal* (ordp (rank x)) 't)
(por* (pequal* (ord< (rank (cdr x)) (rank x)) 't)
      (pequal* (consp x) 'nil))
```

`Len.admit_valid` constructs the operation by structural recursion on the cons
tail. The recursive call occurs exactly in the non-`NIL` `CONSP` branch. The
body evaluation proof handles atoms and improper lists and realizes the exact
source equation under base compatibility. In a model assigning `RANK` its
seed behavior, separate lemmas validate ordinal recognition and the original
`CDR` decrease on that live branch. They prove validity of the two exact
formulas above in that model. Replaying event 316 still requires its prior
history and the original ordered appeals in `Proofs/utilities/admit-len.proofs`
(SHA-256 `f8b83af0292596f952ac1b93ed1fed4aedf5f3e97aba96336461faca66830382`).
The independent shape fixture exercises the header and rejection with the proof
list missing. The recursive model replay below checks the original appeals with
their actual preceding context. [LEN theorems][len-thms] · [Termination source][termination]

### Recursive definitions with a self-free measure

The source call map includes calls in IF tests, recursive actuals and applied
lambdas. For a direct self-call the map lists the outer entry before its argument
entries. The executable evaluator computes the arguments before making the outer
call. A lambda's map lists its actuals' demands first and substitutes into its
body's entries. A conditional lists the test's demands first, then the demands
from the selected branch with its source ruler. The profile checks the original
translated body and the exact ordered source map. It checks all call arities and
lambda binders, and requires the actuals and rulers of each lambda body entry to
close over the local formals. The source checks the measure in the extended
arity table. This model profile requires the measure itself to be free of calls
to the new function. [Call-map and obligation source][termination] ·
[DEFINE source][define-event] · [Recursive definitions][recursive-defs]

The ordinal recognition appeal gives a well-founded order on input lists via
the evaluated measure. At each current input, Lean considers the total
interpretation that uses recursive results at smaller inputs and returns NIL
at other calls of the new signature. Freshness proves that this assignment
preserves the prior axioms and theorems, so the exact checked termination
appeals hold in this interpretation. It also preserves the primitive and
ordinal assignments. The self-free measure has the same value in both
interpretations. [Recursive theorems][recursive-thms] ·
[Assignment preservation][define-extension]

The demand list is evaluated in that interpretation, so an inner recursive
result can affect the next actual or the selected branch. The live demands
form an ordered sublist of the original source map. For a lambda, the equality
of local and source-substituted actual and ruler values follows from the checked
binding and closure constraints. Each demanded call has non-NIL rulers in the
same interpretation in which its progress appeal holds, so the appeal forces
its computed arguments to decrease. Therefore every selected application of
the bounded callback uses a genuine recursive result. Agreement at those
computed arguments preserves the whole value, including subsequent tests and
lambda bindings. This gives the original defining equation in the independent
total term semantics. [Lambda guard][standalone-lambda] ·
[Recursive theorems][recursive-thms]

The evaluator checks the ordinal comparison before recursive execution and
selects one IF branch. The original admission checker still checks every supplied
termination appeal. A cyclic definition without those proofs fails admission.
The regressions exercise nested argument values, recursive tests and lambda
bindings that contain recursion in both the actuals and the body.

The modeled reconstruction checks original LEN at event 316 with its
termination appeals and actual prior context. It also checks the preinstalled
`NFIX` at 83 by matching the protected formals and raw body and assigning the
admitted logical operation. [Reconstruction and byte inventory][construction] ·
[Protected runtime entries][runtime-table]

Event 377 DEFINE `MEMBERP` exercises recursion in a lambda body. Its
`OR` translates to a lambda, and the recursive branch is demanded only when the
bound equality test is NIL. The separate cutoff at event 377 reports 33
arities, 73 axioms and 359 theorems. [MEMBERP source][memberp-source] ·
[OR translation][or-translation]

| Event 377 artifact | SHA-256 |
| --- | --- |
| Original command, including newline | `79a9af6da193cd84fadd7d510eb9edae54a0350c9177897304176b39cd1cc590` |
| `Proofs/utilities/admit-memberp.proofs` | `001dc73f74220272133075f01bf1a53d859ad77ddfcdffae5112307edb2023bf` |

The nested definition at event 1915, `LOGIC.FLAG-TERM-VARS`, computes a recursive
result on `(CDR X)` and passes it as the accumulator to a recursive call on
`(CAR X)`. The separate `measure_ignores_suffix` theorem checks that `(RANK X)`
ignores that accumulator. The general evaluator uses the admitted proof list
and evaluates the actuals and rulers in the bounded interpretation.
[Term variables source][term-vars-source] · [Recursive theorems][recursive-thms]

| Event 1915 artifact | SHA-256 |
| --- | --- |
| Original command, including newline | `9f915517e4aae9682263aa7485aaaa9445644d68f2311584e5ef81057249fc7e` |
| `Proofs/logic/admit-logic.flag-term-vars.proofs` | `c08e0dc171c4e21a057a96c86b39140b53a686378831bf0f593e97cd9981fb73` |

The hash-verified modeled reconstruction checked events 1–3,309 through
`VERIFY LOGIC.PROOF-LISTP-OF-LOGIC.SUBPROOFS-WHEN-LOGIC.PROOFP`.
It checked 3,039 VERIFYs and 270 DEFINEs, including 179 recursive definitions.
The final model has 285 arities, 325 axioms and 3,035 distinct theorems.
The 3,309 exact proof files total 1,182,509,893 bytes. The run includes
`LOGIC.FLAG-TERM-VARS` at 1915, `LOGIC.FLAG-TERMP` at 1929 and
`LOGIC.FLAG-PROOFP` at 3276.

## Conservative SKOLEM extension

`SkolemEvent.admit_conservative` starts from the actual executable admission result
and a model of the prior state. The executable freshness guard requires a new
logical name absent from the old axiom and theorem tables and from the base and
ordinal signatures. Any preinstalled runtime key must be identical to the source
key. The admitted body checks in the old arity table, which proves that changing
the new signature leaves the body invariant. The proof preserves the old formulas
at every valuation, installs exactly the declared arity, and validates the exact
guarded clause inserted by admission. Every other call keeps its value, including
other arities of the same name. [SKOLEM admission][skolem-event] ·
[Conservativity theorem][skolem-thms]

For each argument tuple the proof chooses a satisfying object if the old
interpreted body has one. Otherwise it retains the prior function value at
that tuple. The new assignment makes the admitted witness body non-NIL whenever
some object would. The Lean driver pairs the admission state with a proof of
`State.HasModel`, which existentially quantifies a valid interpretation. Erasure
removes the proof and the classically chosen function from the executable. The
runtime checks the original DEFINE, VERIFY and ordered termination appeals,
including after a SKOLEM. The source error stub serves as protected metadata.
[Proof model][skolem-defs] · [Conservativity theorem][skolem-thms]

### The source witness at event 3310

The original command declares `LOGIC.PROVABLE-WITNESS(X, AXIOMS, THMS, ATBL)`
with bound variable `PROOF`. Its body is the conjunction

```lisp
(and (logic.appealp proof)
     (logic.proofp proof axioms thms atbl)
     (equal (logic.conclusion proof) x))
```

For each four-tuple of object values, if any object makes the interpreted body
non-NIL, the result must make the same body non-NIL. The constraint is vacuous
for tuples with no witness. The original 160-byte command, including its
newline, hashes to
`db5efac14f6d497c22d77e22999e2a70601231adf603a6e471f651306fe69314`
and carries no proof list. An executable witness selector would require a
separate total construction. [Source %defchoose][provable-witness-source] ·
[SKOLEM admission][skolem-event]

The modeled reconstruction reached event 3310 from the pinned seed after
checking all 3,309 preceding records and their 1,182,509,893 proof bytes. It
then admitted DEFINE `LOGIC.PROVABLEP` at 3311 and checked the original
witness-dependent VERIFYs, including
`FORCING-LOGIC.APPEALP-OF-LOGIC.PROVABLE-WITNESS` at 3315. The checkpoint
sampler observed event 3315 at 1,648.90 seconds of native elapsed time.
[Reconstruction inputs][construction]

### Measured modeled replay

The run targeting the fidelity VERIFY modeled events 1–4,316 in order. It
accepted 3,938 VERIFYs, 377 DEFINEs (221 recursive model extensions), and one
SKOLEM. The prefix used 4,315 external proof files totaling 1,629,899,184 bytes.
The ordered accepted commands, including newlines, hash to
`407a7fbaa2ad33a48c0403175094a9fc17e0aa49c9882895f778cc506a4c0e94`.

The 60-minute wall cap ended the run with status 124 after 3,600.025 seconds,
including input staging. The highest 20-second RSS sample for the native
process was 6,329,140 KiB. The last accepted event was 4,316 VERIFY
`FORCING-LOGIC.APPEALP-OF-BUILD.DISJOINED-COMMUTE-OR`. Event 4,317 was the
first pending event. The log recorded no semantic rejection. The modeled
fidelity VERIFY at 4,611 remained pending in that run. [Reproduction](#reproduce) ·
[Reconstruction inputs][construction]

| Boundary | Command SHA-256 | External proof SHA-256 |
| --- | --- | --- |
| 4316 VERIFY `FORCING-LOGIC.APPEALP-OF-BUILD.DISJOINED-COMMUTE-OR` | `ec9576c224942f4f1ce36d61258b98258bd10c0a1dd4ad02ac049daa747f8de2` | `3ac49dd53ba3585043953e2f0e31eb5f423640ede1892ea87b9426de975fa2b2` |
| 4317 VERIFY `FORCING-LOGIC.CONCLUSION-OF-BUILD.DISJOINED-COMMUTE-OR` | `870a0b422953748f026e0d5b9662f35f5f055ae7be5d851da2c51ced501814f9` | `440af5193078c1b6fc8d06a74b6bdfa07bfd128bec4b668d98cfd2e24621e365` |

### Indexed modeled replay

The modeled driver uses the exact arity-index idea from [#6201][graph-profile].
It builds a fresh index for each proof or list of termination appeals. Inserting
from the end of the list preserves first-match lookup for every name, including
duplicate keys. The shared Level 1 traversal, syntax checks, exact rule tests,
formula membership and admission guards use their original inputs. DEFINE builds
the index from the prepared arities and checks the original ordered proof list in
the prior theory. [Indexed checker][indexed-defs] · [Lookup and admission theorems][indexed-thms]

`Event.admitIndexed_eq` proves equality of the entire admission result for every
event and state. `Event.replayIndexed_eq` lifts that equality to the ordered fold.
The modeled driver uses the equality to feed the existing model-extension
theorems with a successful original admission. It starts with the proved seed
and processes every original event in order. The state receipt is written on
success for comparison with the earlier admission replay. [Modeled driver][model-driver]

The hash-verified run modeled every event through 4,611, the original fidelity
VERIFY `INSTALL-NEW-PROOFP-LEVEL2.PROOFP` under the Level 1 checker. It
accepted 4,189 VERIFYs, 421 DEFINEs (222 recursive model extensions), and one
SKOLEM, using 4,610 proof files totaling 1,765,651,318 bytes. The final state has
437 arities, 477 axioms, and 4,185 distinct theorems. Both receipt digests match
the [earlier admission-only run][pre-switch-admission] and the table in
[Sequential Level 1 admission](#sequential-level-1-admission). The measured
run exited 0 in 37:25.59 with 6,330,704 KiB maximum RSS, including digest
verification and staging on Debian 13 x86-64. Other repository checks overlapped
part of the run. Event 4,612 is the subsequent SWITCH. [Reproduction](#reproduce)

Phase timings on original proof files used independently scoped reads and a
candidate context projected from prior commands for profiling. The timings
separate the reader and typed appeal decoder from admission. The baseline probe
used #6200.

| Event | Proof bytes | Baseline reader + decode | Baseline admission | Indexed reader + decode | Indexed admission |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 886 | <1 ms | <1 ms | <1 ms | <1 ms |
| 316 | 47,341 | 8 ms | 4 ms | 8 ms | 3 ms |
| 1458 | 12,087,881 | 5,500 ms | 13,099 ms | 5,505 ms | 4,904 ms |
| 2915 | 31,046,893 | 16,560 ms | 94,511 ms | 16,652 ms | 14,744 ms |
| 4304 | 1,318,094 | 4,174 ms | 48,830 ms | 4,218 ms | 5,223 ms |
| 4317 | 697,445 | 4,058 ms | 46,090 ms | 4,049 ms | 7,638 ms |
| 4611 | 28,999 | 6 ms | 23 ms | 8 ms | 9 ms |

The proof-only model invariant can be carried across an authorized switch in a
future integrated driver. `FirstSwitch.switch_authorized` preserves the whole
history state while changing the checker selector. Such a driver needs to keep
the raw-command guards and collect the checked receipts for the original
candidate DEFINE at 4,579 and fidelity VERIFY at 4,611 during replay.
Post-switch graph admission supplies baseline derivability for VERIFY and for
the ordered termination obligations of DEFINE. A model-preservation proof would
need to use those derivability results with the actual admitted successor. The
source candidate's interpreted flag function still needs correspondence with
native Level 2 acceptance. [Switch and graph theorems][switch-graph]

The [model-preserving first-switch integration](milawa-modeled-first-switch.md)
uses those receipts and graph derivations in the same modeled replay stream.

## Bootstrap coverage

The table inventories the source dispatcher clauses. The opt-in
[staged checker slice](milawa-staged-checker.md) covers a frozen VERIFY/SWITCH
protocol and the first added branch.
In host generation the tactic certificates precede `tactics-acl2` and `interface-acl2`.
The latter uses the ACL2 Level 11 certificate. The host then generates the ordered
utilities, logic, Level 2 through Level 11, and user streams. Independent standalone
replay starts with `logic.proofp` and an empty theorem table. It consumes utilities
and logic under that checker and checks the following transitions. The previous checker
must accept the successor’s fidelity formula before SWITCH can select the successor.
The user stream stays at Level 11. The alternative inline exporter inlines proof files,
preserves SWITCH and strips FINISH. [Generation graph][make] · [Standalone replay graph][final] ·
[Installation protocol][install] · [Inline export][export]

| Transition | New dispatcher clauses | Main addition | Bootstrap source |
| --- | ---: | --- | --- |
| 1 → 2 | 26 | Propositional builders | [level2][l2] |
| 2 → 3 | 56 | Equality, IFF and literal builders | [level3][l3] |
| 3 → 4 | 34 | Clause splitting, calculation and trace helpers | [level4][l4] |
| 4 → 5 | 25 | Equality traces, clause update and applied lambda helpers | [level5][l5] |
| 5 → 6 | 3 | Simple splitting and factoring | [level6][l6] |
| 6 → 7 | 1 | General clause splitting | [level7][l7] |
| 7 → 8 | 2 | Rewrite traces and a definition-context wrapper | [level8][l8] |
| 8 → 9 | 1 | World-indexed unconditional rewriting | [level9][l9] |
| 9 → 10 | 1 | Conditional rewrite plans | [level10][l10] |
| 10 → 11 | 1 | World-aware tactic skeleton compiler | [level11][l11] |

Counts exclude predecessor fallback and commented cases. Level 2 has 26 method
comparisons, from `BUILD.COMMUTE-OR` through
`CLAUSE.AUX-LIMSPLIT-CUTOFF-STEP-BLDR`. This corrects the count of 25 in
[#5687](https://github.com/hiloopai/silmaril-lean/pull/5687). The ACL2 host can skip proof
compilation under `%building nil`. Its model also exposes raw Lisp attachments and has
admitted ACL2 lemmas in the Level 11 partition book, with corresponding Milawa
`%autoprove` calls. An ACL2 book certificate and the independently checked Milawa proof
stream are different forms of evidence. The host build, remaining logical stages,
automation, original per-file proof reader and the full independent replay remain unverified
by this library. Silmaril’s ACL2 starting point is the landed [#5521 commit][acl2-base].
Its ACL2 book development and [#5442][pr5442] check translated definitions and supply
Lean derivations. An interpretation between their
ACL2 fragment and Milawa would require a shared object domain, name and arity mapping,
and a proof of satisfaction preservation. [Host build switch][building] · [Admitted host lemmas][host]

## Reproduce

From the repository root, use the pinned `lean-toolchain` and run:

```sh
lake build --wfail SilmarilMilawa
lake query SilmarilMilawa:modules
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/Checks.lean
bash scripts/check-layout.sh
python3 -I tools/milawa/replay.py
```

The test file checks malformed wire data and rejected proof structures, and runs
`#print axioms` on the public soundness, compatibility and guard theorems. The Python wrapper checks
both input pins before invoking Lean and passes the verified source and event bytes directly.
Replay executes the proved checker using Lean’s evaluator. A successful run reports both
theorem names as accepted.

Use `--kernel PATH --events PATH` for local copies of the full pinned inputs. To supply only
the initial appeals, take the first 2,622 bytes of the pinned mirror, including the opening
list delimiter. Lean reads two complete events from that prefix.

```sh
head -c 2622 100.events > initial-prefix.events
python3 -I tools/milawa/replay.py --kernel milawa2.lsp --prefix initial-prefix.events
```

The wrapper verifies the local prefix against its own byte count and digest. The direct
Lean driver is available for inspecting inputs outside the wrapper’s provenance check.

Check the full initial theory without loading a proof stream. Omit `--kernel` to
fetch the pinned source automatically. The Lean audit prints the theorem dependencies
and the source audit prints the number of exact structural matches.

```sh
lake --no-cache --no-ansi --fail-fast build --wfail SilmarilMilawa
lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/InitialTheoryChecks.lean
python3 -I tools/milawa/replay.py --initial-theory --kernel /path/to/milawa2.lsp
```

Exercise the admitted DEFINE model prefix and the LEN shape and branch proofs.

```sh
lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/DefineExtension.lean
python3 -I tools/milawa/replay.py --model-prefix 78 --kernel /path/to/milawa2.lsp --events /path/to/100.events
printf '%s\n' '(DEFINE LEN (X) (IF (CONSP X) (+ 1 (LEN (CDR X))) 0) (RANK X) NIL "Proofs/utilities/admit-len.proofs")' | sha256sum
```

Check the modeled profile with the pinned reconstruction. The wrapper
verifies the source, manifest, stage indexes and each staged proof.
The modeled driver starts from the proved seed, opens each proof in a fresh
label scope, and flushes a checkpoint after each accepted record.
The command targets the fidelity VERIFY at 4,611 with a 65-minute wall cap.
A timeout leaves the completed prefix in the log.

```sh
lake --no-cache --no-ansi --fail-fast build --wfail SilmarilMilawa milawa-model-prefix milawa-admission
lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/RecursiveDefine.lean
lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/SkolemModel.lean
lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/Indexed.lean
timeout --signal=TERM --kill-after=15s 65m python3 -I tools/milawa/replay.py --model-reconstruction \
  --kernel /path/to/milawa2.lsp --manifest /path/to/reference.tsv \
  --reconstructed /path/to/books/projects/milawa --through 4611
```

Check sequential admission with either of the two opt-in inputs. The second command
takes a tree produced using the pinned reconstruction procedure and starts again at the
first Utilities event. It runs the opt-in `milawa-admission` executable compiled from
the same Lean driver. `--through` selects the last event to attempt, up to 4,611.

```sh
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/Admission.lean
python3 -I tests/milawa/check_reconstruction.py
python3 -I tools/milawa/replay.py --admission
lake build --wfail milawa-admission
python3 -I tools/milawa/replay.py --reconstructed /path/to/books/projects/milawa --through 350
```

For an end-to-end measurement of the full pre-switch replay, build the executable
first and use local copies of the pinned inputs. This measures the wrapper, proof
file verification and staging, Lake and the native checker together.

```sh
LC_ALL=C /usr/bin/time -v python3 -I tools/milawa/replay.py \
  --kernel /path/to/milawa2.lsp --manifest /path/to/reference.tsv \
  --reconstructed /path/to/books/projects/milawa --through 4611 > pre-switch.log
```

| Measured prefix | Wall time | Maximum RSS |
| --- | ---: | ---: |
| 350 events | 16.52 s | 1,177,628 KiB |
| 4,611 events | 1 h 55 min 43 s | 6,330,576 KiB |

The measurements used GNU Time on Debian 13 x86-64 with the pinned Lean nightly
and a prebuilt checker. The full runs overlapped. Source reconstruction was
completed before timing.

Use `--kernel`, `--events` and `--manifest` to supply local copies of the pinned inputs.
The tests cover malformed commands, ordering of termination proofs, protected names and
preinstalled witnesses, theorem history, and stopping on missing or altered proof files.

For the independent Level 1 comparison, use SBCL and a temporary directory. The shared
authored fixtures exercise both verdicts for functional equality and base evaluation,
and for beta reduction and instantiation over applied lambdas. The primitive fixtures cover
all twelve operations and a sum above the simplified runtime’s bound. The beta fixtures
cover shadowing, simultaneous substitution, exact right sides and lambda guards. The induction
fixtures exercise all four obligation families, ordered case and hypothesis shapes, inactive
and inconsistent cases, and the proper-list profile. The same suite compares the ordinal
functions on finite, transfinite and malformed objects. The reference driver loads the pinned
standalone source up to its image-save event and calls its own ORD functions, appeal
recognizer and proof checker. Both runners verify the specified verdicts. For
`OUTSIDE-PROFILE` the reference must accept and Lean must reject.

```sh
(
  set -eu
  milawa_tmp=$(mktemp -d)
  milawa_source="$milawa_tmp/milawa.lsp"
  curl -fLsS -o "$milawa_source" \
    https://raw.githubusercontent.com/acl2/acl2/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp
  printf '%s  %s\n' 7d02cc564b294aa6239567f2f368e52ce54fbbce2e81f4458c56a86da1b7c2ce "$milawa_source" |
    sha256sum -c -
  trap 'rm -r "$milawa_tmp"' EXIT
  for suite in primitives beta induction; do
    fixture="tests/milawa/level1-$suite.sexp"
    sbcl --script tests/milawa/primitives-reference.lisp "$milawa_source" "$fixture" \
      > "$milawa_tmp/reference"
    lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/milawa/Primitives.lean "$fixture" \
      > "$milawa_tmp/lean"
    diff -u "$milawa_tmp/reference" "$milawa_tmp/lean"
  done
)
```

The opt-in modules live under `opt-in/milawa/Silmaril`. Use
`Silmaril.Logic.Milawa.Thms` for the proof API and
`Silmaril.ProofFormats.Milawa.Defs` for the reader. Declarations remain in
`Silmaril.Milawa`. The Lake globs reserve the Milawa prefixes for the opt-in
library. The theorem header uses the existing ACL2 ordinal library. The replay reader
imports the core definitions and Common Lisp reader.

[tree]: https://github.com/acl2/acl2/tree/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa
[archive]: https://web.archive.org/web/20160424193800id_/http://www.cs.utexas.edu:80/~jared/milawa/jitawa-core/readme.html
[mirror]: https://github.com/melvinzhang/milawa-on-jitawa/blob/2e0928f66a86e87acf352fe77dd608de89e19017/100.events
[license]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1-L31
[proofp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L1-L31
[acl2-license]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/LICENSE#L1-L29
[compact]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/compact-print.lisp#L1-L7
[gpl]: https://github.com/HOL-Theorem-Prover/HOL/blob/652d1f0aad5cd537ed1e5d470ba3444e70ba470e/examples/theorem-prover/milawa-prover/core.lisp#L16-L31
[jitawa]: https://www.cl.cam.ac.uk/~mom22/jitawa/
[thesis]: https://www.kookamara.com/jared/milawa/Documentation/dissertation.pdf
[paper]: https://www.cl.cam.ac.uk/~mom22/2015-jar-milawa.pdf
[terms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L325-L410
[formulas]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/formulas.lisp#L43-L61
[labels]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1878-L1902
[appeals]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L42-L150
[substitution]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/substitute-term.lisp#L155-L195
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L1150-L1191
[primitives]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L782-L795
[initial]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1339-L1357
[axioms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1345-L1609
[first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L112-L129
[second]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L264-L275
[events]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1813-L1846
[make]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/Makefile#L120-L249
[final]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/final-checks.sh#L49-L110
[install]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/core.lisp#L1460-L1548
[export]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/jitawa/export.lisp#L52-L108
[l2]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level2/level2.lisp#L103-L106
[l3]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level3/level3.lisp#L132-L135
[l4]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level4/level4.lisp#L140-L143
[l5]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level5/level5.lisp#L139-L142
[l6]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level6/level6.lisp#L140-L143
[l7]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level7/level7.lisp#L140-L143
[l8]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level8/level8.lisp#L156-L164
[l9]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level9/level9.lisp#L198-L205
[l10]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level10/level10.lisp#L197-L204
[l11]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level11/level11.lisp#L210-L217
[building]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/core.lisp#L647-L734
[host]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level11/partition.lisp#L67-L145
[pr5442]: https://github.com/hiloopai/silmaril-lean/pull/5442
[acl2-base]: https://github.com/hiloopai/silmaril-lean/commit/ca95b3d58a39cdd8b0df9d74ccbdd1df9337080b
[functional-equality]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L694-L717
[base-eval]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L815-L882
[define-extension-defs]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Extension/Defs.lean
[define-extension]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Extension/Thms.lean
[len-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Len/Thms.lean
[recursive-defs]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Recursive/Defs.lean
[recursive-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Recursive/Thms.lean
[prefixp-badguy-source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp#L2055-L2066
[skolem-defs]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Skolem/Defs.lean
[skolem-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Skolem/Thms.lean
[indexed-defs]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Indexed/Defs.lean
[indexed-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Indexed/Thms.lean
[model-driver]: ../../tools/milawa/ModelPrefix.lean
[graph-profile]: https://github.com/hiloopai/silmaril-lean/blob/e2436dec54b336f8442a02babe8445603e900577/docs/projects/milawa-level2-proof-graph.md
[switch-graph]: https://github.com/hiloopai/silmaril-lean/blob/e2436dec54b336f8442a02babe8445603e900577/opt-in/milawa/Silmaril/Logic/Milawa/FirstSwitch/Thms.lean
[pre-switch-admission]: https://github.com/hiloopai/silmaril-lean/pull/5834
[provable-witness-source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/logic/proofp-3-provablep.lisp#L37-L40
[term-vars-source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L218-L238
[memberp-source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp#L414-L425
[or-translation]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1063-L1089
[len-source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp#L53-L63
[seed-defs]: ../../opt-in/milawa/Silmaril/Logic/Milawa/InitialTheory/Defs.lean
[seed-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/InitialTheory/Thms.lean
[object-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L108-L127
[primitive-objects]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L141-L171
[simplified-overflow]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L93-L101
[beta-rule]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L787-L808
[standalone-lambda]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L361-L405
[lambda-arities]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L443-L464
[lambda-substitution]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L742-L766
[standalone-beta]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L794-L810
[lambda-semantics]: https://github.com/HOL-Theorem-Prover/HOL/blob/652d1f0aad5cd537ed1e5d470ba3444e70ba470e/examples/theorem-prover/milawa-prover/milawa_logicScript.sml#L129-L176
[standalone-induction]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L887-L944
[disjoin]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/disjoin-formulas.lisp#L44-L51
[standalone-sigmas]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L722-L740
[standalone-ord]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L215-L246
[acl2-ord]: ../../Silmaril/Logic/ACL2/Ordinals/Thms.lean
[define-event]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1697-L1755
[runtime-table]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L151-L218
[surface-translation]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1051-L1230
[termination]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1235-L1337
[skolem-event]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1757-L1811
[construction]: https://github.com/hiloopai/silmaril-lean/blob/3c32f035337e055ba24a0327b8a4f9ee8a9e6644/docs/projects/milawa-first-switch.md
[ordinal-definitions]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/primitives.lisp#L1522-L1568
[ordinal-initial]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1578-L1609
[ordinal-wf]: https://github.com/HOL-Theorem-Prover/HOL/blob/652d1f0aad5cd537ed1e5d470ba3444e70ba470e/examples/theorem-prover/milawa-prover/milawa_ordinalScript.sml#L152-L168
