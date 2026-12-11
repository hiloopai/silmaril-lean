# Link Lem files and transfer named claims

Use [`Silmaril.Logic.Lem.Standard`][api] (re-exported by `Silmaril.Logic`) for proofs or
[`Standard.Defs`][client] for the executable client. Pick `.hol` or
`.isabelle` to select declarations. Supply the complete import closure as
filename/text pairs. The existing [file linker](lem-elaboration.md) resolves
imports, orders dependencies, checks each active declaration in its preceding
scope and retains the typed chain. No per-file policy or external search path
is needed. For inlining through primitive installations and checking deep
HOL4 or Isabelle/HOL interpretations of foreign sites, see the
[native target guide](lem-verified-targets.md).

```lean
module
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

open Silmaril.Logic.Lem

def files : Elaboration.Sources := [
  ("use.lem", "import Bits
    assert someOn : exists (x MEM Bits.flags). match x with false -> false | true -> true end
    assert allOn : forall (x MEM Bits.flags). x"),
  ("bits.lem", "let flags = [false; true]")]

def observe (t : Surface.Target) : Elaboration.Check (List Bool) :=
  (Standard.linkSources t files).map fun d =>
    d.development.claims.map Elaboration.Claim.run

#guard (observe .hol).toOption == some [true, false]
#guard (observe .isabelle).toOption == some [true, false]
```

A false claim is a successful observation. An error carries a source span and
a diagnostic. The [kernel-checked example][example] proves the parse, link
and two observations for a named pair of files, then proves entailment for
one claim and failure of entailment for the other in both target rooms.

## Use the same development across clients

| API | Result |
| --- | --- |
| `Standard.linkSources target sources` | `Linked target sources` with `.source.parsed`, `.source.inputs`, `.prepared` and `.development`. |
| `Standard.linkFiles target files` | A prepared table and a `DevelopmentWith` indexed by the supplied ASTs. A caller using this route supplies any required parse evidence. |
| `Standard.linkSources target sources (some Standard.fullPredicates)` | The same client with classical structural equality and quantification. `linkFiles` accepts the same argument. |
| `Standard.linkSources target sources (some Standard.fullPredicates) (some (Standard.fullReals target))` | Also interpret Num's mathematical real operations. Use `none` in the third position if the files need only arithmetic. |
| `Standard.linkSources target sources (profile := Standard.mathematical target)` | Enable full predicates, exact reals, unique description and mathematical collections. The same named argument works on `linkFiles` and `prepare`. |
| `Standard.prepare target files` | A carrier table, policy and hooks for all files in the batch. |
| `prepared.start sources` | Link a dependency-closed prefix on that table. |
| `Standard.linkAfter linked more` | Link only the new files. The result certifies the concatenation of the original named inputs and the new ones. |
| `linked.specialize path sizes args expected` | A typed import of an unqualified numeric family, including sizes absent from the result type. Both arities, constraints and the closed type must agree. |
| `linked.specializeQualified path sizes args expected` | A typed import at the source type of a class-qualified numeric family. The final inventory supplies the dictionaries in declaration order. |
| `linked.signature` | The [pinned development](lem-development.md) used by both target institutions. |

The [shallow Lean macros](lem-shallow.md) `lem_standard%`, `lem_prepare%`,
`lem_start%` and `lem_resume%` use this client. For native values, pass
`.development` to `lem_export%` or the shallow lookups. Use `Claim.run` to observe the designated runtime.
The generic model used by `Claim.value` can interpret primitives differently.

Prepare the **whole batch** first when a later file declares a new datatype
or witness. For instance, parse `base ++ client` with
`Elaboration.parseSources`, call `Standard.prepare`, then `p.start base`
and `Standard.linkAfter d client`. This preserves earlier definitions without
replaying them. A carrier-changing continuation requires a fresh whole-batch
link. Preparation alone installs no values and gives no visibility to an
unimported declaration.

## Select mathematical interpretations

`Standard.Profile target` has independent `predicates?`, `reals?`,
`description?` and `collections?` fields. All default to `none`. Use
`Standard.mathematical target` for all four. For instance, pass
`(profile := { description? := some Library.Structural.Description.full })`
to enable only unique description. An explicit `some` in either positional
argument takes precedence over the corresponding field.

For a successful link, apply `prepare_profile` to `linkSources_prepared`
or `linkFiles_prepared` to recover the four selections on the final table.
`Prepared.start_prepared` and `linkAfter_prepared` identify the table
throughout a continued link.

### Unique description

The [description operator][description] interprets `Function_extra.THE`
on the whole argument carrier. For a predicate with exactly one solution
it returns the declared `Just` of that solution. Otherwise it returns
`Nothing`. Installation checks the scheme and requires the allocated
`Nothing | Just of 'a` variant. Even if a later definition could
implement the same name, a malformed specification fails here.
`Linked.description` requires the specification job with the THE
publication in `Function_extra`. It gives the checked source signature
and the runtime equation at every type assignment, including after
extensions. Use `Library.Structural.Description.spec` and `missing`
to distinguish the two outcomes. The [pinned HOL4 printer](lem-structural.md#two-meanings-of-the)
resolves `$THE` to an option eliminator with a different scheme.
Its spelling alone cannot realize the source operation.

For a shallow value at the description scheme, `Linked.description_value`
also takes proof that the public name resolves to the canonical key.
It returns a layout on the prepared table and a `DescriptionEquation`
for that value. Both [target theorems][description-targets] use this
same equation, even for an export looked up after a continuation.

- `DescriptionEquation.hol4` instantiates the argument at the full
  target carrier and compares the decoded option with a typed
  [lifted-choice term][hol-choice]. The equation allows arbitrary target
  constructors. The HOL4 specification itself requires injectivity of
  Some and disjointness from None.
- `DescriptionEquation.isabelle` takes an injection into the target
  carrier and a typed operand denoting a predicate. It must agree on
  the image and have no witnesses outside it. The checked optional
  description then evaluates to the embedded source result.

#### Checking the named specification

After linking, call [`Standard.TheSpec.validate?`][the-spec] on the
`Linked` value. A result `some proof` contains the actual
`Shallow.NamedObligation` at `["Function_extra", "THE_spec"]` and
`proof.property : proof.val.Holds`. Use `Development.obligation_origin`
for the claim in its declaration frame or `Development.adapted_sentence`
for entailment in the pinned institution.

In the [original claim][the-source], the nested quantifier constrains the
domain of the outer predicate. The checker elaborates the original
expression and retains an arbitrary Eq dictionary. For both prover
selections, the first field of the Maybe instance and the payload
comparison reduce to equality over all Boolean predicates. There is no
assumption that the dictionary satisfies any laws.

`TheSpec.eval_matrix` uses the full quantifier, the intrinsic data
operations and the two symbol equations at one Maybe layout. Its proof
is independent of linking policy. `Linked.descriptionAt` and
`Standard.Variant.exported` establish the equations for the installed
description and constructor at the same prepared layout. The source
scheme uses the constructor's empty size vector for kernel reduction.
`Description.sourceScheme_eq` identifies it with the catalogue scheme.

The validator checks the whole lowered sentence after four rounds of
expanding agreeing bodies and contracting applications. It compares
symbol identities and type arguments without running mathematical
operators. `none` is inconclusive, including for an absent claim, a
different instance body or a term needing further reduction. The
[kernel test][the-test] links the original claim with reduced imports
on both selections. Changing the Maybe instance or weakening the inner
comparison to `x = x` still links. The validator declines both.

### Sets and maps

`Standard.fullCollections target off` enables the
[mathematical catalogue][collections]. It interprets set and map
updates, finiteness, subset tests, graphs and relation closure. Supply
`off` to choose results outside the specified domains of partial
operations. Leaving a slot empty disables that partial operation.
The preset uses the carrier point for choice from an empty set, zero
for infinite size, an empty list for infinite enumerations and the
seed for an infinite fold. Finite map enumeration lists the graph.
No general agreement on enumeration order is assumed.

`Prepared.collections_eq` identifies the catalogue when
`p.collections? = some m`. `Prepared.collections_none` gives the
executable catalogue in its absence. `Prepared.collections_preserves`
keeps every successful executable lookup. In particular, map union and
the dependency of lookup on the prepared Maybe codec still reduce by
`rfl`. `Prepared.collections_foreign` excludes foreign operations
even if `off` supplies a value. This includes `Set.findMin`,
`Set.findMax` and HOL4's ordered conversion. The Isabelle/HOL
ordered conversion takes a supplied comparison on finite sets.

### Full predicates

The executable default has no interpretation of quantification over an
arbitrary carrier. In proofs, use `some Standard.fullPredicates`. To stage
a check, leave `q : (D : Core.TypeModel) → Standard.Predicates D` abstract
and pass `some q`. Its proof identifies the interpretation with universal
quantification over **all** elements. Both the equality installer and the
quantifier checker use the same primitive in the current world. It can
be compared at a fixed scheme without evaluating a predicate. For an
incremental link, use `prepare target files (some q)` or start with
`p.withPredicates (some q)`. Continuations inherit that choice.

A proof of `(Standard.linkFiles t files (some q)).isOk = true` can reduce
even when the values of the exported functions cannot. Given certified
parses and the resulting batch, `Standard.linkSources_of_files` identifies
the exact named link. Checking a particular file can still require
evaluating Boolean equations, for example to justify a replacement.
Do not infer truth of a claim from success of the checker.
The [regression][tests] quantifies over functions and uses the exported
equality law on functions `Nat → Bool` without a decision procedure.

A selected empty representation confirms a preceding specification at its
scoped type. Imported aliases keep its canonical key. Inactive methods may
refer to the signature in their private checking context. Active references
fail. Such a site has no replacement body and no runtime symbol.

The [inline default rule](lem-directives.md#an-unavailable-inline-default)
is already included. For a fresh local specification an unrestricted inline
may refer directly to an unavailable key of a compatible type. The very
next declaration in that lexical block must explicitly select this target
and implement the same name. The linker checks its body against the original
signature. This also works in a nested module in a later file. Files from
carrier preparation cannot authorize a deferral. An implemented default
still needs an agreement proof for its replacement.

`Prepared.verifyAt` first tries the common directive checker. For
`Maybe.fromMaybe` it can expand the saved definitions once and compare
the result with the original match. [List verifiers](lem-lists.md#automatic-empty-list-test)
cover `null`, `reverseAppend`, `partition` and `splitAt`. For
`null` the full predicate interpretation and pattern tests come from
the preceding world. The visible class inventory supplies candidate
factory keys. The verifier must prove that the actual method used by
the replacement computes structural equality. A key alone is insufficient.
All of these checks return evidence at the original scheme before the
linker updates the preferred expansion.

### Basic_classes comparisons

Supply full predicates to link [Basic_classes][basic] and its Bool import.
`ToIsabelle.Basic.structural?` recovers structural equality at every
pointed carrier for either target. This includes products and functions.
The five explicitly undefined default comparisons and `pairEqualBy`
have checked signatures and no callable implementation on either target.

Use [`Standard.GenericCompare.validate? linked`][cmp] to certify the
inferred `genericCompare`. For a re-export pass its public path as the
second argument. The check resolves the canonical key at the one-parameter
scheme, compares the saved body and recovers the unique ordering layout
and all three constructor symbols used by the target reader. It never
runs the supplied predicates. A failed check is inconclusive.

For a certificate `c`, `c.branch δ less equal x y o` characterizes when
the actual shallow application equals constructor `o`. It returns `LT`
if `less x y`, `EQ` if only `equal x y` holds, and `GT` if neither
holds. No comparison laws are needed. This result is independent of
the predicate supply. The [continued client][cmp-tests] uses the
selected class equality to prove a priority assertion in both target rooms.

### Mathematical numbers

The fourth argument of `linkSources`, `linkFiles` and `prepare` selects
the real catalogue for the entire development. Use `some (Standard.fullReals target)` in proofs.
The [operation list][fields] uses exact reals. For a negative argument
HOL4's square root has no witness and the client selects zero. Isabelle
returns the negation of the square root of the opposite argument.
An arbitrary supplied `RealModel target` must prove equality of its
whole list with that interpretation on every carrier table.
`RealModel.eq_full` and `Predicates.eq_full` identify certified supplies
with the canonical ones.

In a prepared model `Num.real` denotes Lean's `ℝ`. Without the supply,
checking an external real specification fails. The unused `float32`
and `float64` heads denote bit patterns of their respective widths.
The original unresolved type printers are retained in `foreignSites`.
No floating-point arithmetic or native interpretation of those printers
is provided. [The type-header laws](#num-type-headers) describe which
admitted models retain these choices.

## Carriers and dispatch

The [prepass][carriers] fixes the scalar library, length-indexed vectors,
characteristic sets, partial maps, exact rationals and 32- and 64-bit words.
It selects the machine-word width and proposes [witness layouts](lem-indreln.md#carriers-and-execution-limits)
in lexical scope. `Datatype.Adapter.prepareOver` allocates nominal groups,
records and transparent aliases in dependency order. `Standard.allocate`
then builds the witness types over those carriers. Only declared names enter scope.
Agreement proofs refer to the final table. `Prepared.maps` and
`Prepared.words` retain the qualified heads without publishing their names.
The map carrier includes infinite domains. Its [finite-map comparison](lem-collections.md)
requires a finite domain.
`Prepared.vectors` proves `Numeric.Vector.types p.types = p.types`.
`Prepared.library`, `Prepared.numeric` and `Prepared.wordAdapter` include equality proofs for the
published `adapterAt` operations. Their executable forms move primitive
inclusions across the equality so unrelated hooks still reduce in the kernel.

- [Library](lem.md) checks external specifications and active Bool bodies.
  Uninterpreted opaque heads are rejected. [Numeral conversion](lem-classes.md)
  requires the visible inline Num class, a determined type and a selected
  dictionary. There is no default numeric type.
- [Rational, integer and fixed-width operations](lem-numbers.md) use the target-specific
  Num and Num_extra catalogues. The HOL4 profile chooses quotient zero and
  remainder equal to the dividend for signed division by zero. This pins
  one completion of the unspecified HOL4 operations. Isabelle fixes those
  same zero-divisor values. The word operations use signed comparisons
  and unsigned division. For rationals, HOL4 uses zero as the reciprocal
  of zero. Missing Isabelle operations in Num_extra are recorded without
  creating callable symbols. `Prepared.realTypes` identifies the numeric
  catalogue's carriers with the prepared table. `numberAt_eq` proves
  that moving a value and its observation separately performs the exact
  transport of the operation. `numbersAt_rules` identifies the runtime
  policy with the original catalogue policy. The existing rational,
  integer and string entries keep their positions and types.
  Keys and schemes remain reducible.
- [Machine_word](lem-words.md) selects the first canonical opaque `tyN`
  in that file. Its executable profile assigns width N to **every**
  phantom argument. A missing or second distinct width is rejected.
  The Size hook uses the same class inventory as Set and Map. Qualified
  casts and injections need a dictionary for the result index. Within
  a wrapper, the implicit index of `size` needs one rigid parameter and
  its local Size dictionary. A selected inline definition takes precedence
  over the instance method.
  Fixed int32/int64 bit operations in Word need no phantom width.
  HOL4 chooses coordinate zero for out-of-range finite indexing in field
  insertion. The noncomputable all-width model and mathematical real
  operations are outside this executable profile.
- [Set and Map](lem-collections.md) use the preceding class inventory,
  including inactive fields and ASCII aliases. Uniform operations use
  the characteristic-set and partial-map carriers. Map union prefers
  the first operand on HOL and the second on Isabelle. The Map type
  printer requires `Prepared.maps` and the selected spelling (`fmap` for
  HOL4 or `Map.map` for Isabelle). The function printers check the live
  projected scheme, formals and operand order. The executable
  catalogue alone cannot interpret set fold. Structural equality needs a full predicate model,
  also absent from the executable policy.
- [Datatypes](lem-datatypes.md) and [numeric families](lem-numeric.md) share
  the ordered vector profile. Sized constructors have no ordinary entry at a
  sample width. For a nominal head the publication includes both
  `types` and `typeBindings`. An abbreviation publishes just its
  binding. Use `Namespace.typeBindingAt` to retrieve the ordered type
  and size slots and transparent body in their lexical scope.
  [Patterns](lem-patterns.md) and [collections](lem-sugar.md)
  use the same [constructor, field and vector views][views].
  [Local match proposals](../../../Silmaril/Logic/Lem/Standard/LocalMatch/Defs.lean)
  infer outer parameters of local functions, quantified matches or
  matches on a record field. For a dotted scrutinee such as
  [`s.remaining`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefInstructionSemantics.lem#L59-L64)
  the lexical resolver must find a value prefix in the scope of the
  formals. The fresh selector instance shares its result type with
  the patterns. Every arm contributes constraints in its
  own scope. A restricted binder shares an element type with its domain,
  including a projected record field. The [closed solver](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Thms.lean)
  requires a unique assignment on all allocated slots.
  For a written flat tuple, `Prepared.tupleProposal` can instead ask the
  existing collection and record solver about the separate components and
  regroup its scheme, including unused polymorphic slots. An unsigned
  application headed by a visible monomorphic function or constructor
  can use `applicationProposal`. This reuses `matrixHint` and the closed
  solver. In [PPC register numbering](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefInstructionSemantics.lem#L603-L635),
  `CRBit` fixes the domain of the nested arithmetic. In the record
  builders that follow, each tuple let shares the initializer's type
  with the pattern. Its bindings enter only the continuation.
  [BuilderTests](../../../Silmaril/Logic/Lem/Standard/LocalMatch/BuilderTests.lean)
  checks the inferred arrows with local dependencies and exercises a
  shadowing state parameter. These routes propose types only.
  The common checker must check the original body, coverage,
  dictionaries and source tuple boundaries before publishing a value.
  The [regressions](../../../Silmaril/Logic/Lem/Standard/LocalMatch/Tests.lean)
  exercise both routes through a second file.
- <a name="whole-example-checkpoint"></a>The [Whole example checkpoint](../../../tests/lem/checkpoint.py)
  inspects the original jobs in each example and its imports without
  executing the examples or generated clients. Run it from the repository root.

  ```sh
  python3 -B tests/lem/checkpoint.py --examples --supplements --whole-examples --native --out /tmp/readings.json
  ```

  On 2026-12-11, an independent run from a clean Silmaril checkout at
  `231c6ed6016b6a616abe464c18e1b9b104b36a2f` reported `certificate = true`
  for every example accepted by [Lem at `3802cb04`](../../../tests/lem/check.py).
  The reader matched 5/5 HOL4 examples (511 root jobs and 16,800 active
  imported job occurrences) and 12/12 Isabelle/HOL examples (790 root
  jobs and 44,327 active imported job occurrences). Counting imported
  jobs in each example closure and target gives **62,428 matched job
  occurrences** in total.

  All eight controls passed. Seven HOL4 closures retained the
  `MachineDefValue` rejection for unavailable `lxor`. Lem typechecked
  `cmm.lem` for Isabelle/HOL but failed to emit its theory. These
  runtime observations establish neither a kernel proof of the run
  nor correctness of generated prover scripts.

  The [Whole audit](../../../tests/lem/examples/Readings.lean) uses
  each closure's actual hooks. It extends the library bundle with
  PPC relation readings and mutual nominal equations for OCaml Light.
  It reads [HOL4 bitwise reservations](../../../Silmaril/Logic/Lem/Library/Word/Installation/Bitwise.lean),
  the [orders supplied on imports](../../../Silmaril/Logic/Lem/Library/Whole/Supplied.lean)
  and [Cmm representation requests](../../../Silmaril/Logic/Lem/Directives/Cmm/Whole/Read.lean)
  at their original installation sites. A reservation provides no
  operation. A representation still needs the corresponding target
  interpretation to justify an equation about generated code.
  [Single](../../../Silmaril/Logic/Lem/Recursion/Nominal/Single/Read.lean)
  reads the Cmm traversal and the OCaml Light collection and predicate
  folds. The [local selector](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Local/Defs.lean)
  admits the ordinary recursive reader when the additional rules cannot
  issue the given group. It declines if their syntax may apply.
  Cmm keeps the target-specific traversal and parameter patterns.
  OCaml Light installs witnesses in their written order, with checked
  binder proposals from the pin. Its [relation reader](../../../Silmaril/Logic/Lem/Indreln/Source/Separate/Whole/Thms.lean)
  recovers the written operands under the direct, mapped or separate
  contract. A fallback for [ordered list equations](../../../Silmaril/Logic/Lem/Recursion/Spine/Clauses/Written/Read.lean)
  uses the same hooks and component. In
  [OCaml Light](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1322-L1332)
  it reads three right-hand sides for `num_tv` and two for `shiftE`
  under their original scopes. [`Reading.bodies_eq` and `meets`](../../../Silmaril/Logic/Lem/Recursion/Spine/Clauses/Written/Thms.lean)
  recover the original operand order and typing obligations. With
  standard data and lists and a realization of the preceding
  expression forms at each type assignment, `Reading.unique`
  characterizes the unique solution of the checked list equations.
  `Reading.runtime` identifies the installed symbol in the designated
  model. A source certificate does not prove operational termination.

  PPC keeps guarded library operations,
  partial patterns, [recursive search](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Written/Read.lean)
  and type-only signatures. The search equations leave exhaustion
  unconstrained. This link selects the designated result. It never
  recovers operations unavailable on HOL4. Cmm uses the
  [scoped reader](../../../Silmaril/Logic/Lem/Pattern/Source/Completion/Whole.lean)
  for refutable parameters in the root alone. Its
  [signed reader](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Signed/Thms.lean)
  can recover tuple grouping in a quantifier or comprehension
  from a unique original signature and its local context.
  In PPC the [listed reader](../../../Silmaril/Logic/Lem/Pattern/Source/Completion/Listed.lean)
  permits explicit matches in the linked input files. It checks
  membership by exact filename and both endpoints of the scrutinee
  and each arm. It grants no function, parameter or do-pattern rule.
  [Class-managed definitions](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Scoped.lean)
  are installations. Only the root and the exact imported
  [Utils path](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefUtils.lem#L37)
  can use the scoped class reader. It checks the declaration filename,
  pattern locations and grouped arguments of constrained callbacks.
  The [type-only signature reader](../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Signatures/Whole.lean)
  checks the identity transition and absent implementation in MachineDefTypes.
  `--native` compiles the checker.
  The reference selections are HOL4 and Isabelle/HOL.

  Each `whole.root` row identifies one issued job, its source
  declaration, position, form, number of outer operands and reader
  result. A group counts once. `rhs` lists the outer value forms
  in clause order. A decline does not by itself diagnose an inner
  expression. The checkpoint compares the complete projected syntax
  to the pinned parser, checks the jobs against the active declarations
  and lists selected module actions and signatures without jobs in
  `noJob`. An incomplete link reports its diagnostic and has no rows.

  `exampleReadings` separates upstream checking from successful linking.
  Only issued jobs of checked roots count towards `positiveRootForms`.
  Generated output is a separate upstream observation. For each target
  and imported path, identical lists of job kinds, source offsets and
  matches share one entry with all the roots that used it. A different
  contextual result gets its own entry. Imported rows do not increase
  root totals. A match means the reader justified the original job
  under the indicated policy. A claim match covers its matrix and
  says nothing about its truth. `allMatched` requires every job of
  the entire closure, including imports. On the same linked history
  and reader, `certificate` records whether
  [`ReaderAt.readBuild?`](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Readings.lean)
  returned a certificate containing the readings. The checkpoint
  rejects disagreement with `allMatched`, as justified by
  [`report_all`](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Report/Thms.lean)
  and [`readBuild_isSome`](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Checked.lean).
  The ledger records the Boolean observations. It does not serialize
  the certificate or prove a given run by kernel reduction.

  The pinned [regression](../../../tests/lem/example_adapters.py)
  requires the certificate for every upstream-positive example,
  including Isabelle Cmm despite its emission error. It checks the
  two original OCaml Light groups, their keys and operand counts.
  It also requires the original HOL4 link rejection at `MachineDefValue`.
- The [example checkpoint](../../../tests/lem/checkpoint.py) accepts a
  separate, optional policy for the twelve complete pinned example roots.
  Run it from the repository root with the [compiler prerequisites](../../../tests/lem/check.py).

  ```sh
  python3 -B tests/lem/checkpoint.py --examples --supplements --example-adapters --native --out /tmp/lem.json
  ```

  The `adapted` entry for each target uses the [same paths](../../../tests/lem/examples/Whole.lean)
  as the ordinary replay. Cmm uses parameter completion and its target
  adapters. OCaml Light adds mutual nominal traversals, list collection
  and predicates. PPC uses the checkpoint's guarded supplements, point
  completion, register search and type-only declarations confined to
  `MachineDefTypes`. The [Storage driver](../../../tests/lem/examples/PPC.lean)
  shares those pattern and type-only settings but needs no search rule.

  The [independent checks](../../../tests/lem/example_adapters.py) compare
  the selected value clauses and relation names from the pinned syntax
  tree with public lookups, saved bodies and predicate installations.
  `upstream.printedValues` includes declarations without interpretations.
  Each successful replay accounts for the entire dependency order and all
  open and closed claims. It leaves the claims unevaluated.

  On Isabelle the checker reads back the complete printed value interfaces
  of InstructionSemantics (74), Storage (45), Thread (54) and System (6).
  It checks the ordered public tables against the original declarations.
  `checkedSchemes` records the comparisons by filename **after** each link,
  including all 179 in the final 37-file System world. The
  [alignment checker](../../../Silmaril/Logic/Lem/CrossTarget/Order/Export.lean)
  checks types, source tuple grouping and dictionary identities.
  `params` and `slots` map installed indices to printed indices.
  The printer puts the last Thread declaration, `thread_trans`, first.
  `accept_sync_barrier_ack_action` exchanges two parameters.
  `fetch_cand` needs `Basic_classes.Eq` on parameter 0. All other
  alignments are identities with no class requirements. The other files
  have selected-site checks only. Neither check proves agreement with
  generated code.

  The checkpoint requires eleven adapted Isabelle roots and four HOL4
  roots. It pins the first rejection of the ordinary profiles at
  Basic_classes line 55 and, for mathematical PPC, List_extra line 163.
  Adding the library supplies leaves the partial match at Utils line 38.
  On Isabelle, removing just the type-only rule leaves
  `compare_instruction_instance` without a definition at file close.
  Removing just register search fails at InstructionSemantics line 426.
  Utils exports the bounded loop `fix` without a saved expansion.
  BitwiseCompatibility on HOL4 exports only types for its seven operations.
  In all seven Value closures the adapted HOL4 checker rejects the
  declaration at line 116 and the producer rejects its `lxor` use at
  line 117.

  Pinned Lem emits OCaml Light for both targets. With each declaration
  linked separately, the mathematical profile stops at the nominal
  traversal on line 324.
  Both `adapted` and its `mappedWithoutBatch` control stop at
  [line 1548](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1536-L1550).
  The second control includes binder proposals for all 310 rules.
  The printed `JdomE_cons_witness` needs a recursive `JdomE` child
  followed by a child from the **earlier** `JdomEB` declaration.
  Treating that second call as a Boolean guard would lose a field.

  `witnessSeparate` uses the [opt-in separate installer](lem-indreln.md#separate-installations)
  on the untouched root and 17 imports. It checks all 46 issued
  declarations in order, all 310 clauses, the 264 symbol schemes and
  38 checker groupings. The domain client accepts the correct
  `JdomE_cons` witness and rejects a wrong second tuple component
  from either child. It also runs the substitution client below.
  The producer rejects the domain client's `JdomE_cons_witness`
  expression. This additional policy leaves the `adapted-ok` counts
  and both first-rejection controls unchanged.

  `witnessInterval` runs the [existing interval checker](lem-indreln.md#mapped-premises-in-ocaml-light)
  on the same root and 17 imports. It contributes **no** `adapted-ok`
  count. `Chain.check` joins the 31 witnessed groups and retains their
  order, heads, binders and premises. The 15 later groups stay separate.
  Temporary requests and annotations only propose types and layouts.
  The checker compares 264 lowered schemes and 38 checker result groupings.
  This link uses no extra policy for partial matches or parameters.
  On each selection the pin emits a witness-taking client but rejects
  an expression naming `JTinxsub_tuple_witness`. The modeled client
  checks three successful substitutions and one mismatched tag.
  These cases require no omitted child evidence. For nonempty mapped
  premises the mathematical checker quantifies over finite evidence.
  This gives no executable decision procedure or agreement with generated
  prover code. The [separate OCaml tests](lem-indreln.md#ocaml-light-domains-indices-and-stores)
  cover repeated `shiftt` bindings and an unbound `jTidxsub`.

  Cmm typechecks for Isabelle but the producer cannot emit its
  unrestricted comprehension. On both targets `withoutParameters`
  fails coverage at `det_read` on line 937. The [parameter policy](#link-the-untouched-cmm-file)
  chooses the result carrier's point on a miss and keeps explicit match
  coverage strict. The replay checks all [15 theorem obligations](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L2167-L2254)
  in source order, including keys and body lines. `closedClaims` means
  the propositions have no free schema parameters. They contain
  quantifiers and remain unevaluated and unproved by this checkpoint.
- For a separate mathematical HOL4 link, append `--ppc-recovery` to
  the example checkpoint command. This adds a `hol.recovered` entry
  for each of the seven Value closures and leaves `hol.adapted` and
  `hol.upstream` unchanged. The pin has no HOL4 environment for these
  roots. Even on the recovered side the printed scheme comparisons
  use **Isabelle**. `xorOnly` records the next missing operation,
  `land` at Value line 159. The full policy supplies `land`, `lor`,
  `lxor`, `lnot`, `lsl` and `asr`. Logical right shift `lsr` stays
  type-only. HOL4 and Isabelle still have different library supplies.

  The [recovery adapter](../../../Silmaril/Logic/Lem/Library/Word/Compatibility/Recovery/Defs.lean)
  takes an explicit list of operations. It reuses the prepared word
  basis and accepts only a specification block in `BitwiseCompatibility`
  without a source implementation or HOL4 printer. The ordinary
  Isabelle word checker must recognize the signature and the next
  active printer. The compatibility shifts take the unsigned value of
  a **32-bit word** as the count. The [pinned Word operations](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L541-L585)
  take natural counts.

  [`Recovery.installed`](../../../Silmaril/Logic/Lem/Library/Word/Compatibility/Recovery/Thms.lean)
  uses a matching specification job in the combined policy and requires
  the other rules to delegate this site to Standard. `excludes` rules
  out a Standard value at that HOL4 site. The [example driver](../../../tests/lem/examples/Recovery.lean)
  proves delegation for the actual supplies and adapters on both targets.
  `certifiedWords` lists successful checks of the job, canonical public
  lookup and saved body. `Certified.targets` equates the two induced
  readings on **all** inputs without equating the surrounding models.
  In particular `lxor` agrees with the HOL4 `Word.int32Lxor` primitive
  and Lean's bitwise XOR. The [kernel example](../../../Silmaril/Logic/Lem/Library/Word/Compatibility/Recovery/Tests.lean)
  uses two small files. The whole-source replay runs the proof-producing
  checks as a program. It does not kernel-replay either complete system
  or establish native compiler agreement for the PPC transitions.
- The [PPC Storage replay](../../../tests/lem/ppc_storage.py) attempts the
  [original Isabelle root and its 33 imports](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefStorageSubsystem.lem).
  Run `python3 -B tests/lem/ppc_storage.py` to require the final
  inductive relation and its printed scheme. Use `--control` to run
  `Indreln.Source.Adapter.checkBatch` without a reader at the original
  relation site and require rejection of the set display at line 526.
  Use `--ordinary` for a prefix through line 516 with the same intact
  imports. The test uses the checkpoint
  supplies, point completion for partial matches and type-only
  specifications in `MachineDefTypes`. The
  [checker](../../../tests/lem/examples/Storage.lean) compares all 44
  saved values with the compiler's printed types after linking.
  In the extended world of a later client, it checks that conditional
  write failure is always permitted by the candidate and that the
  action preserves every state. These equations hold at arbitrary
  type assignments in the runtime and its induced Isabelle reading.
  They do not prove the transition rules or validate native Isabelle
  theories. HOL4 stops in [Value](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefValue.lem#L116-L117)
  where the pin rejects `lxor` and there is no selected operation.
- [Qualified match proposals](../../../Silmaril/Logic/Lem/Standard/LocalMatch/Qualified/Defs.lean)
  use the preceding class inventory when an unsigned function applies
  a qualified function to a final numeral or matches one or several
  qualified applications. A single substitution constrains the formals,
  scrutinee and every arm. All remaining type variables must occur in the
  exported arrow. A numeral must have a ground carrier. Dictionary
  requirements come from the instantiated references in the scrutinee
  **and** the arms. A formal that shadows the called name stays with
  ordinary inference and may require a signature. A separate proposal
  uses the same visibility check for conditional branches with tuple lets.
  Both routes check the original expression in the preceding world.
  Principality concerns the generated equations only.
  For an unsigned match like
  [`fetch_cand`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefThreadSubsystem.lem#L273-L289),
  a nullary constructor row can expose residual dictionaries. The
  proposal fixes the arrow from all rows, then follows grouping and
  final conjuncts without crossing a binder. It checks an overloaded
  comparison between a local application and a constructor application
  at that arrow. This limited proposal must still suffice to check
  every original arm. For patterned callbacks a field can fix the
  whole monotype. In a `function` expression the shared pattern type
  constrains the domain of that arrow.
  The [dictionary test](../../../Silmaril/Logic/Lem/Standard/LocalMatch/Qualified/Tests.lean)
  proves which of two methods with identical Core types determines the
  condition and which supplies the selected result.
  The [FIFO tests](../../../Silmaril/Logic/Lem/Standard/LocalMatch/Position/Tests.lean)
  use the original [PPC declarations](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefUtils.lem#L151-L202)
  in a small executable scope. The five position and ordering helpers
  each require `Basic_classes.Eq 'a`. The insertion helper is polymorphic
  without a dictionary. `LocalMatch.Position.definition?` recovers the
  public symbol, its agreeing saved body and the corresponding class note.
- The [abstract types of Cmm](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L182-L197)
  use the allocated `Tid_hol of nat` and `Loc_hol of nat` variants.
  Both `location` and `cvalue` use `location_hol`, as written.
  Source typing still distinguishes all three opaque heads and the variants.
  [Allocation](../../../Silmaril/Logic/Lem/Standard/Abstract/Defs.lean)
  checks the preceding wrapper schema and realizes the saved regular and
  indexed groups in order, so fields of later datatypes use these carriers.
  This pass runs only for the three qualified Cmm keys. Each HOL declaration
  requires one adjacent selected replacement. Isabelle selects none and
  uses the same pointed carriers as an interpretation of its abstract types.
  No theorem identifies those carriers in an arbitrary Isabelle model.
- [Recursion](lem-recursion.md), [inductive relations](lem-indreln.md) and
  [classes](lem-classes.md) install checked bodies or packages. Their
  specialized body languages have limits. Symbolic overloads need an explicit
  signature. [Class-qualified families](lem-numeric.md#class-constraints-on-symbolic-families)
  resolve overloads before ordinary numeric calls. A varying class goal
  needs a sized nominal head and an unconditional first default. A source
  alias cannot bypass dictionary insertion or supply a hidden argument.
- [Directives](lem-directives.md) check inline equations and interpreted
  Boolean, function and HOL ordering tokens. Ordering needs the declared
  Basic_classes variant and its actual constructor keys. A recognized
  form commits even on error. The combined reservations prevent ordinary inference from
  bypassing dedicated checks. [Dispatch][dispatch] keeps backend theory
  imports and eligible external printer templates in `linked.foreignSites`.
  Annotated Num conversion printers must agree with the scoped specification.
  The [list policy](lem-lists.md) checks the exact selected printer and live
  scheme in List, List_extra and Sorting. The selected Num printer for
  HOL integer negation can use the same token as certified Boolean negation.
  Its qualified name and scheme distinguish the two. Duplicate
  representations through an alias fail. Foreign type printers and sorts
  are also reported. These sites supply no backend agreement equation.

`Prepared.externalRules` excludes plain bindings and expression steps.
`Prepared.external_iff` and `Prepared.cataloguePart` show that this
restriction preserves the catalogue derivations. An external printer
therefore cannot account for a source pattern binding.
`Prepared.importReference` and `Prepared.importBinding` give the
free global and named binding conditions for the wider import policy.
The record and pattern inversions use these facts and the absence of
premise-based import rules, independently of the number of catalogues.

The executable relation handler needs a finite or decreasing implementation.
`Prepared.logicalHooks` offers full-space semantics for plain predicates via
the same policy and the generic linker. It is noncomputable. Generated
functions still require executable implementations and result carriers.
Preparation reserves a pointed option for `Maybe.maybe` unless the input
defines the type. For the declared variant `Nothing | Just of 'a`,
the [structural adapter](lem-structural.md) supplies the proved equivalence
with `Option`. Generated modes and map lookup return actual source
constructors. A different schema cannot provide this result interpretation.

## Cmm order and HOL4 printers

The [Cmm order definition and directive](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L126-L144)
disagree with the [HOL4 constant](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/pred_set/src/set_relationScript.sml#L750-L781).
The original source takes the set first and tests a **reflexive** linear order.
HOL4 takes the relation first and tests an **irreflexive** strict linear order.
At Boolean elements the first argument already fails native type checking.

Use the [opt-in adapter](../../../Silmaril/Logic/Lem/Standard/Cmm/Adapter.lean)
with a mathematical plan for the full import closure. Pass
`(Standard.Cmm.adapter p).hooks` to `Elaboration.linkFilesWith`,
`linkSourcesWith` or `linkAfter` for HOL4. It includes the
[set operations](lem-directives.md#cmm-set-operations) and
[nominal traversal](lem-recursion.md). Use `(Standard.Cmm.isabelle p).hooks`
for the traversal with Isabelle's selected definitions.
The two added HOL4 sites leave the frame and preferred expansions unchanged.
The order directive requires the original token, canonical subject and typed
equations for both Cmm functions and the preceding
[Relation exports](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/relation.lem).
The predecessor directive checks the comprehension with its original edge direction.

After linking, [`Standard.Cmm.verify? p dev`](../../../Silmaril/Logic/Lem/Standard/Cmm/Thms.lean)
recovers both public keys, installed foreign sites and saved-body equations.
It derives the membership, union, subset and finiteness laws from the actual jobs.
For a larger policy, `verifyWith?` needs the Standard component and a proof
of `Schemas.Imports`. If the two declaration relations are unchanged,
`importsOfDeclarations` derives that proof from the installed jobs.
Bounded comparison can fail to recognize equivalent bodies.

Only the exact canonical keys and schemes of `countable` and
`minimal_elements` offer their ordinary types to the signature reader.
This lets a projection in `fringe_set` constrain the polymorphic result.
For record and collection proposals, the pattern solver also constrains
literal labels in tuple formals and returned lists. The checker still
requires coverage of refutable formals under this policy.

* `Certified.laws` applies to every pointed element type, dictionary, set and
  relation in the designated interpretation. It certifies `relOver`,
  `isTotalOrderOn` and the source conjunction separately.
* `OrderPrinter.blocks` rules out the raw head. Even after swapping the
  arguments, both predicates hold together exactly when the set and relation
  are empty. They can also agree by both being false. On a singleton, the loop
  satisfies only the source and the empty relation satisfies only the strict
  predicate. Removing the diagonal of a source order gives a strict order.
* `Prefixes.law` quantifies over predecessors throughout the carrier.
  Only the right endpoint must belong to the set.

### Link the untouched Cmm file

The strict clients reject the [partial parameter of `det_read`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L936-L944).
To supply a value on a parameter miss, prepare all imports and Cmm with
the mathematical profile and choose the corresponding
[parameter adapter](../../../Silmaril/Logic/Lem/Standard/Cmm/Parameters/Defs.lean).
For example, given the HOL4 plan `p` and parsed files `fs`, use

```lean
Elaboration.linkFilesWith _ _ (Standard.Cmm.Parameters.hol p).hooks fs
```

On Isabelle use `Standard.Cmm.Parameters.isabelle p`. Both wrap the
preceding policy with `p.parameterOver`. The same hooks work with
`linkAfter`. Neither relaxes coverage of explicit matches. For
`det_read`, a hit requires a second list entry labeled `"vse"`.
A miss returns the result carrier's point, here `false`. The source
row alone specifies no value on a miss.

* [`Parameters.formal?`](../../../Silmaril/Logic/Lem/Standard/Cmm/Parameters/Defs.lean)
  locates an ordinary structured definition job such as `["Cmm", "det_read"]`.
  [`hol_denotes` and `isabelle_denotes`](../../../Silmaril/Logic/Lem/Standard/Cmm/Parameters/Thms.lean)
  identify the final symbol with a checked row at every type assignment.
  [`Parameter.Step`](../../../Silmaril/Logic/Lem/Pattern/Partial/Parameter/Defs.lean)
  records the original pattern, checked body and first-hit or point equation.
  Qualified definitions are installation jobs outside this inversion.
* `Parameters.verify?` recovers the HOL4 order and predecessor laws
  after completion. HOL4 uses the two mathematical set operations.
  Isabelle keeps the selected `true` and identity bodies for
  `countable` and `minimal_elements` and the abstract carrier choices
  described above.

The [replay](../../../tests/lem/cmm_order.py) links both unedited import
closures, checks retained certificates, the final exports and the inferred
dictionaries. For `consistent_hb`, `Eq` and `SetType` concern the
relation's element type. For `compose`, the imported pair instance
requires `SetType` on each output endpoint after `Eq` on the shared
middle type. Each saved body must have the public scheme with those
leading arguments. A [later file](../../../tests/lem/standard/cmm_instances.lem)
specializes the two exports using `bool`, `nat` and `int`. The native
run checks Lem's `-print_env` signatures and the OCaml dictionary
order at both the definitions and the calls.
The replay requires the strict coverage error, continues the prefix
with a Boolean caller and rejects
changed directives and imported bodies. It checks the mathematical
interpretation without executing noncomputable predicates.

With a built pinned HOL4 checkout, it also checks
[closed native laws](../../../tests/lem/standard/cmmOrderScript.sml) for
the order, composition and matching rows. Two completions preserve all
`det_read` hits yet disagree on an empty list and a wrong label.
No agreement with the native function on misses is assumed. The original
theory never calls the order printer. The added caller must fail at its
first argument. The native replay adapts only the ML flag API for
`apply_tree`. Pinned Lem's Isabelle emitter rejects the unrestricted
comprehension at line 142. See the [shared audit](lem.md) for other roots.

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Standard.Cmm.Tests +Silmaril.Logic.Lem.Standard.Cmm.Parameters.Tests"
python3 -B tests/lem/cmm_order.py --hol4 "$HOLDIR"
```

## What the proofs establish

See the [public statements][thms] for the precise hypotheses.

- `linkAfter_continues` needs success of the named continuation. One embedding
  preserves every old named claim and has bijective reduct for the pinned
  models. `Development.Continues.trans` composes these results.
- `Linked.named_targets` needs a successful canonical claim lookup with
  observation `b`. Empty-premise entailment in the pinned source and both
  restricted target institutions is equivalent to `b = true`. The HOL4
  theorem works for every name supply. Target selection fixes one source
  development before either lowering. Different selections can give different
  source meanings.
- `linkSources_separated`, `linkFiles_separated`, `Prepared.start_separated`
  and `linkAfter_separated` need success of the corresponding call. Use
  `Build.undefinedSource` for the source specification and
  `Build.noImplementation` to exclude both constants and numeric families
  at its key, including earlier worlds.
- `Linked.structural` needs a specification job with the structural
  publication in `Basic_classes`. It recovers the source profile and
  the equality law at every pointed type assignment in the final world.
  Use `Op.Realized.shallow` for an export resolving to the canonical key.
- `Linked.external` needs a specification job with the symbol's publication
  and canonical key. `Linked.number` needs a specification job and a
  successful number catalogue lookup. The catalogue keys are provably
  disjoint from the scalar, Boolean and list constructor keys.
  `Linked.word` uses a specification job and an enabled word lookup.
  `Linked.collection` uses a specification job and the operation's
  canonical key. It identifies the checked source profile, supplied value
  and dictionary-application equation in the extended world.
- `d.development.familySpec k` retrieves the namespace and written
  scheme at the original `val` by canonical key. `Linked.numericSpec`
  recovers the typing derivation and the exact profile at `world.familyAt k`
  when the scheme has no class predicates. `Linked.qualifiedNumericSpec`
  handles nonempty predicates and includes the dictionary arrows in
  the final profile. A sized constructor or inferred family need not
  have a written `val`.
  `Linked.specialize_source` characterizes ordinary imports through
  any public path resolving to that key. Supply assignments by name.
  The checker uses declaration order within each kind, enforces the
  written ranges and compares the instantiated type. The final
  dictionary table and the public namespace must both be free of
  qualified-family metadata for that key. For explicit argument lists
  use `Numeric.Adapter.standard_specialize_at` or
  `Numeric.Adapter.standard_specialize_pending`.
  `Linked.numeric` needs a plain binding job publishing a family. It
  recovers either an ordinary or a dictionary-passing body realization.
  `Linked.qualifiedNumeric` selects the second if the binding has the
  supplied right-hand side and its preceding specification has class
  predicates. Use `Numeric.Adapter.Constrained.Body.eval` with the
  recovered realization and `Applies.denotes` with an explicit
  import's `applies` proof. These conclusions concern the final runtime
  at all admitted sizes. `Linked.datatypes` needs a source occurrence
  outside the three opaque scalar declarations in Num and the opaque
  Machine_word heads recognized by the selected profile. The result gives
  the allocation and constructor equations in the final runtime.
- `Linked.typeReplacement` takes an installed type directive with a
  non-quoted RHS and empty printer metadata. It recovers the canonical
  subject, both typing derivations and pointed-carrier equality at every
  parameter assignment. `Prepared.abstracts` records model choices.
  `Linked.substitutions` restricts them to HOL sites in the linked jobs,
  including those retained by `linkAfter`. Use `Linked.substitutions_agree`
  with [`Expansion.eval`, `holds` and the target laws](lem-directives.md#applying-type-mappings-in-core).
  The [Cmm tests](../../../Silmaril/Logic/Lem/Standard/Abstract/Tests.lean)
  exercise a typed function through a later datatype and a re-export.
- `Linked.printer` recovers the concrete catalogue rule at the preceding
  frame and an extension to the final world for every foreign term site.
  For example, `Library.Lists.Records.repAt` preserves the symbolic
  interpretation and `Library.Numbers.Sites.Records.body_after` preserves
  the original checked body. `Library.Collections.Declaration.printer_preserves`
  recovers the canonical subject, the checked template and the unchanged frame.
- `Linked.replacement_cases` classifies a defined term-representation
  job outside `linked.foreignSites`. With `pub.families = []`,
  `Linked.replacement` yields the lowering and the canonical symbol
  equation at every type assignment. For a single-family publication,
  [`Sized.linked`](lem-directives.md#size-polymorphic-function-representations)
  recovers the original operand and its equation at every admitted size.
- `Linked.inlineBinding` needs an installed `let inline` job,
  `OrdinaryInline` at that job and a binding outside the unrestricted
  bare-reference form. An explicit target list always meets the last
  condition. The result is `Directives.Linker.Realized` in the final
  world. It gives the template, the typed lowering of its body and the
  equation for the canonical symbol. Use `Denotes.instances` for open
  applications at arbitrary type arguments. The [regression][tests]
  recovers this evidence for Isabelle’s `List.null` in a continued link.
- `Linked.inlineDefault` takes an unrestricted bare-reference job.
  `OrdinaryInline` excludes the dedicated Bool policy, class metadata and
  local class replacements at that job and at the selected sibling job,
  if one exists. The result gives the original checked equation or
  `Fallback.Discharged`. The latter identifies the source file, module
  block, both spans, the override job and its typed equation at the full
  promised scheme in the final runtime. For a lookup by canonical key,
  import [`Directives.Linker.Fallback.Standard`][fallback] and call
  `Directives.Linker.Fallback.certificate? linked key`. A successful
  lookup provides these facts for the default it found.
- An active relation occurrence suffices for `Linked.relations`. For
  recursive groups, classes and instances apply the corresponding
  `declaredIn` theorem with the supplied `Prepared.governs…` proof.
  `Prepared.patternOrigin` recovers first-match evidence and child lowerings
  for nodes satisfying `needsStep`. Use `Prepared.governsSugar` with
  `Sugar.Adapter.origin_of_governed` on extension-only collection forms.

An arbitrary union need not give a rule exclusive ownership of a node.
For other overlapping constructs use the actual component judgment or prove
the ownership premise of the component theorem. The target statements use
semantic models whose reduct satisfies the linked contract. They certify
neither external kernel executions nor agreement with an upstream printer.

## Varying the input interpretation

Use [`Standard.Denotation`](../../../Silmaril/Logic/Lem/Standard/Denotation/Thms.lean)
with `CrossTarget.Spine.standard linked`. Keep the linked program fixed.
A [development](lem-development.md) admits models via
`Development.follow P linked.development.files.extension C`. The input
contract `C` and batch policy `P` may admit several interpretations,
including different nominal carriers. Admission does not establish claims
in the input files. The [whole-link compiler](lem-link-equations.md#validate-installations-in-the-final-target-model)
uses these source laws to validate qualified calls and recursive clauses
in the same target model as the ordinary defining equations.

* `installation` locates a scheduled installation in the active sources.
  `published` classifies **each canonical callable** in its publication
  as a fresh definition or primitive inside that job. `site_cut` and
  `Cut.inside` factor both the actual symbol map and the contract, even
  for a multi-symbol job. Numeric families, aliases, type bindings and
  printer metadata are outside this classification.
* `Cut.defined` gives the equation at the defining scope. `stored`
  derives the final equation for a fresh symbol from its original
  `bodyAt`. An `inlineAt` replacement can rely on the reference runtime
  and has no such general guarantee. A body equation by itself says
  nothing about agreement with the intended source operation.
* For qualified definitions run `CrossTarget.Scheduled.origin? spine key`
  and `Origin.check`. A successful `Original` identifies the declaration,
  scheme, dictionary order, original instance inventory and exact stored
  syntax. `qualified` fixes one reading before varying the admitted
  model. It requires the standard data operations. `RHS.Agrees.apply`
  covers arbitrary type substitutions and dictionary terms in an open
  caller environment. Direct readings use the independent
  `Classes.Denotes` evidence semantics. For mixed readings this theorem
  reaches the typed child in the lexical dictionary slots. Independent
  semantics for the child's extension forms uses the source clauses below.
  Neither the recheck's success on every job nor equality after
  reselecting instances in a later scope is implicit.
* `Cut.primitive_iff` takes any independently specified relation between
  the old interpretation and the fresh table. It holds in every final
  model exactly when it holds at **every admitted join that can finish
  the suffix**. A stronger, often simpler installer contract enforces the
  relation on every admitted join. Separately, `expand` gives simultaneous
  qualified equations above a given data-preserving input exactly when
  it belongs to `canExtend`. Stepwise coverage suffices for existence
  above every admitted input. An empty contract establishes no existence.

For [ranked recursive groups](../../../Silmaril/Logic/Lem/Standard/Denotation/Recursive.lean),
the checked rank yields a unique solution at each old model.
`Cut.recursive_iff` characterizes clause validity by recomputation there.
`recursive_source` requires identification of the selected batch in the
job and a policy admitting only that solution. Other recursion schemes
need their own equation and existence laws. The
[counterexample](../../../Silmaril/Logic/Lem/Standard/Denotation/RecursiveTests.lean)
changes an imported Boolean function. Keeping the reference table
admits a model in which the original recursive equations fail.

For a [catalogue wrapper](../../../Silmaril/Logic/Lem/Standard/Denotation/External.lean),
`external` requires the actual specification job, canonical owner,
exact template syntax and the library's scalar and primitive basis on
the incoming reduct. It derives the operation's catalogue meaning for
all assignments. An opaque foreign batch instead needs its own relation
for the external operation, including any domain restrictions or choices.
Printer text supplies no runtime law.

### Replace history equations with source meanings

Use [`Standard.Denotation.admitted_iff`][source-laws] to test an ambient
target model. Let `d := CrossTarget.Spine.standard linked`. Supply a list
of canonical keys paired with [`Clause d key`][source-clauses] certificates.
The certificates fix syntax and scope before the input interpretations vary.
For each model prove `Clause.laws` in its Lem reduct. Admission is then
equivalent to **all three** of the following.

1. `Development.Target.permitted` holds on the input reduct. This checks
   the starting contract and every primitive policy at the reconstructed
   preceding definitions, including batches with no named exports.
2. Every selected source clause holds in that same model.
3. Every emitted history equation whose key is absent from the list holds.

`complete_iff` removes the third test when the list covers all emitted
keys. It requires no initial agreement on the defined symbols.

Two expansion tests distinguish which interpretations you have fixed.

* **All primitive inputs.** `unique_expansion_iff` checks `permitted`
  and the local laws in `restore e I`, which recomputes definitions from
  input table `I`. These conditions are necessary and sufficient for a
  unique admitted Lem expansion satisfying the laws and all selected
  source equations. Coverage is optional.
* **Only the initial model.** With coverage and a model-expansive
  translation, `source_expansion_iff` characterizes `canExtend` to the
  locally lawful models by existence of one target model passing the
  complete test above that initial model. Each fresh primitive table
  must meet its own policy. It may have several admissible choices.

Claims have a [separate truth test](lem-link-equations.md#compare-the-output-to-source-expressions).

| Clause | How to obtain the syntax | Independent right-hand side |
| --- | --- | --- |
| `.ordinary` | `ordinary_tree` on a definition job, or a tree emitting the same lexical body | `Tree.denote` |
| `.method` | `projection? d key` checks the original class, target-selected fields, publication and selector syntax | The specified dictionary field |
| `.catalogue` | `catalogue? d (libraryImports linked.prepared) key` checks the original external specification, publication and wrapper syntax | `Library.Adapter.Symbol.meaning` |
| `.direct` | `direct_clause` on a direct `Original` | `Classes.Denotes` with the original instance table |
| `.mixed` | `mixed_tree` on a mixed `Original`, or `readMixed?` with a vocabulary for the source forms | `Tree.denote` with the lexical dictionaries |

For a mixed job the [reader][source-read] opens exactly the dictionary
lambdas and checks the original expression with the
[shared term-guided reader](lem-expression-reader.md). If
`readMixed? o code ok step` returns `some r`, construct

```lean
Clause.mixed o.source r.val code meaning (mixed_saved o r.val r.property.2)
```

Here `r.property.1` proves the tree meets `ok`. An expression clause
requires standard data and list operations and a `Realizes` law at
each type assignment on the lexical reduct. The law describes one
extension form on its ordered children as functions of their local
environments. It may restrict attention to the actual uses by choosing
a condition that the tree meets. The method and direct clauses require
only standard data. `Clause.admitted` derives each equation separately.
`mixed_apply` and `mixed_equation_iff` specialize the mixed equation at
arbitrary types and dictionary terms in the caller's open environment.

Use `(other.sum (Calls.proposer o.source)).step` as the reader step
to include [qualified references and grouped applications](lem-classes.md#source-trees-for-constrained-applications).
`withCalls o.source meaning` interprets the selected evidence using
the inventory at the original installation. Given standard data and lists,
`mixed_laws` needs a realization proof only for the other forms. The
reader can decline a call if it cannot recover its operand grouping.

For a certified foreign wrapper, `Catalogue.holds_iff` gives the
exact condition in an admitted model. The unnamed **input slot** for
that operation must have its mathematical meaning at every assignment.
Other operations may vary. `Catalogue.basis_law` derives this condition
from the full library table, and `library_basis` verifies that table in
Standard's designated input. The [addition regression][source-tests]
checks the lookup in execution and proves the wrapper syntax directly
in the kernel. Changing only its input slot to subtraction yields an
admitted model satisfying every compiled equation while violating the
specified meaning of `Num.natAdd`.

The generic `Installed.interpret` evaluates a supplied adapter term.
Using it leaves that adapter's source meaning unproved. Choose
independent operations and prove the local laws to discharge this gap.
The [complete example][source-tests] covers three keys on HOL, HOL4 and
Isabelle/HOL. It interprets a wildcard by ignoring its argument and a
qualified reference by passing the lexical dictionary. Every eligible
input expands uniquely in this example. A model with the same inputs
and preceding scope that branches on the wildcard is rejected.

Coverage here concerns **definition keys**. Successful linking alone
does not supply a source certificate for every adapter or a law for every
form. In particular, opaque installations still use `Cut.primitive_iff`.
The theorems do not certify native printer output or a prover run.

### When every installation has a source contract

[Whole reconstruction](lem-coverage.md#typing-every-selected-source-site)
accounts for the original declarations, their ordered operands and the
instances of each operand. An installer can emit several equations or
none. Counting definition keys alone misses such declarations.

Use [`Standard.Denotation.Whole`][whole-laws] to check the semantics
of the same installation trees in varying models.

1. Give the Whole contract an independent [`Meaning`][whole-defs].
   It receives the authorized plan, every typed operand tree and a
   candidate interpretation immediately after that job. Restrict along
   the job's own map to read the preceding globals.
2. Prove `inputLaw P R` for the chosen evidence. This checks the
   initial and fresh primitive slots of the job and recomputes its
   definitions before each policy check. `input_iff` quantifies over
   all starting contracts. For one fixed link, `site_iff` is exact on
   the prefix-admitted inputs whose reconstruction can still pass the
   suffix. `site_admitted` works without certificates for the other jobs.
3. Match the batch with `withInputLaw A R P` and apply `matched`.
   Alternatively, use `aligned` if every installation accepted by
   `A` satisfies the law. `Meaning.union` requires both meanings where
   two contracts authorize the same plan. They see the same trees and model.
4. Apply `Justified.target` to a target model solving the history
   equations with permitted inputs. Every scheduled installation has
   a justified reading, and every source clause with its local laws
   holds in the same reduct. [Source claims][whole-claims] still require
   truth proofs.

Existence is separate. Given an **admitted initial model**, bijective
reduct gives exactly one permitted table of initial and installed inputs
(`assignment`). Model expansiveness then gives a target model realizing
the whole table and all the installation laws together (`Justified.joint`).
Target models can differ above that table. For `freshReference`
it suffices that every admitted input has the prepared carriers. With
`pinned`, a primitive batch limits the old input to the designated
runtime. A job consisting only of definitions does not impose this pin.

| Installation | Evidence and supply law |
| --- | --- |
| Datatype | Reuse `Reconstruction.Whole.Datatypes.law`. With a primitive batch, `named_datatype` transports every constructor injection for regular unsized allocations whose constructor keys are fresh and have no saved definition. `pinned_datatype` also covers sized and indexed allocations when the batch is pinned. |
| `Function_extra.THE` | `description_covered` uses `Linked.descriptionAt`, the exact Maybe allocation, publication and absence of an original definition. `ReferenceAt P Description.key` suffices for `description_at`. Both default primitive policies preserve this slot. `Description.spec` and `missing` characterize the result at every assignment. |
| Catalogue wrapper | `wrapper_covered` reflects a `Catalogue` and its publication to the lexical site. Under any policy, `wrapper_valid` identifies the exported value with the incoming slot. Its independent specification holds exactly when that slot realizes the named operation. `libraryAlong_hom` identifies the same slot after earlier installations. |
| Qualified value | `qualified_iff` reduces the input law under any primitive policy to the [class contract](lem-classes.md#checking-a-whole-installation) for the chosen trees. Given standard data and lists in the preceding model, `qualifiedMeaning` gives the new symbol's equation at every type and dictionary assignment and the written body's equation in every lexical environment. |

For a Standard plan `p`, pass the [value callback][whole-read] to
the [prepared expression reader](lem-expression-reader.md#whole-developments).

```lean
let reader := Reconstruction.Expression.Read.Combined.Guarded.reader p
  (Standard.Denotation.Whole.valueReader p (Standard.Denotation.Whole.fresh_at _))
```

On success, `reader.covers` gives a batch matching the input law.
Use `aligned` with the identity implication for installations.
`descriptionReader`, `wrapperReader` and `qualifiedReader` also work
separately. `unionReader` uses Whole's first successful reader.
On a plan authorized by both contracts, it requires that either input
law entail the other for the chosen trees. Both specification laws are
valid. Specifications and qualified definitions are disjoint by operand
count.

Extend the reader with `reader.union ((Reconstruction.Whole.Datatypes.reader
p).atTypes p.types).install` to check datatype jobs as well.
This callback supplies the designated-runtime law. Apply
`named_datatype` or `pinned_datatype` for the candidate model.
For scalar specifications the installer, `libraryHereWith` and
`Library.Adapter.verifySymbol?` use the same incoming operation.
[`Basis.includeAt`](../../../Silmaril/Logic/Lem/Elaboration/World/Carriers.lean)
records carrier equality in the refinement on the input symbol. Its
map can reduce without evaluating a cast of the whole inclusion.
[`Library.Adapter.importsAt_eq`](../../../Silmaril/Logic/Lem/Library/Adapter/Defs.lean)
and [`Standard.scalarAdapter`](../../../Silmaril/Logic/Lem/Standard/Dispatch.lean)
prove equality with the transported imports and adapter. The
[reduced String link](lem-patterns.md#registered-string-and-set-pattern-families)
checks both conversion wrappers and the empty literal in the kernel.

The [kernel regression][whole-tests] links `Maybe` and resumes with
`Num` and `Function_extra`. It matches the entire three-file batch.
HOL4 and Isabelle/HOL each admit models above two different inputs.
Both satisfy unique description. Switching just the addition slot to
subtraction falsifies the catalogue specification while preserving
every compiled equation. Full pinning cannot cover both inputs.
A second check recovers a two-dictionary body before an inline
replacement. Another kernel regression combines a scalar wrapper,
a datatype, a definition and a pattern match in an assertion.

#### Larger declaration policies

For a component `inc : Component p.rules r p.types`, use
`wrapperReaderWith p inc P` under any primitive policy `P`.
`readWrapper?` returns the checked operation, its saved template and
the exact incoming map. `Wrapper.slot_iff` says that a second map
explains this syntax exactly when it selects the **same symbol** for
that operation. Agreement on reference values alone is insufficient.
`libraryHereWith_along` tracks the map through intervening jobs.
`Wrapper.linked` identifies the final named value with that initial
slot in every admitted model, including every type assignment.
`libraryHereWith_basis` proves the reference table at the designated
runtime. For an open input, the catalogue specification still requires
the corresponding operation on that slot.

For `THE`, `descriptionReaderWith p back ref` needs two proofs.
`back : PreservesDescription p.rules r` says that the larger policy
still requires the Standard rule for the exact publication of a plain
specification in `Function_extra`. `ref : ReferenceAt P Description.key`
constrains the fresh primitive in candidate models. Either default
primitive policy supplies this second proof. Forward inclusion alone
permits extra rules to shadow the header.

A [Whole bundle](lem-coverage.md#reading-a-standard-link) can combine
both checks with other readers. Given `all : Supplement.PreservesHeaders
p.rules r`, the following also checks type groups and numeric families.
Use the hooks of the original link.

```lean
open Reconstruction.Whole in
let B := Bundle.headers p inc all 256 hooks
B.readerWith p inc 256 hooks
```

With the weaker allocation and description premises, use
[`Library.Whole.bundleWith`][library-bundle]. For the description
premise, use `PreservesDescription.collections` and `PreservesDescription.unfoldr`
for the respective rule unions. Compose them with `.trans`. These
proofs leave the meanings of the extra operations to their own contracts.
`Bundle.headers` includes the component’s pending class signatures
and qualified values. For an installation-specific input check, use
[`Classes.Reconstruction.Whole.withSignatures`][class-inputs] with
`Development.freshReference` and
`Classes.Reconstruction.Whole.Under.install p inc 256 hooks`.
The [component tests][component-tests] duplicate the addition table.
On both targets the kernel checks that the wrapper reader succeeds
exactly when it selects the installed side, even though both sides
give the same reference value. The tests also check a three-file
mathematical description link with an admitted model on each target.

#### Num type headers

For the [original opaque declarations][num-source], extend any bundle
`B` over the prepared table. The same [callback][num-laws] works with
additional declaration rules and the hooks used by the link.

```lean
open Reconstruction.Whole Standard.Denotation.Whole in
let types := Bundle.ofInstall (NumTypes.reader p)
(B.union types).readerWith p inc 256 hooks
```

The reader checks the singleton declaration in `Num`, the complete
publication, the transition and both namespace views. The original
headers have no expression operands. `Header.typed` derives the
source type in the resulting scope. `Represents.interpret` proves
the pointed carrier from `Prepared.retained`. All points are zero.

| Names in `Num` | Prepared carriers | Transition |
| --- | --- | --- |
| `natural`, `int`, `integer` | `Nat`, `Int`, `Int` | Identity |
| `int32`, `int64`, `rational`, `real` | `BitVec 32`, `BitVec 64`, `Rat`, `ℝ` | One batch per nominal |
| `float32`, `float64` | `BitVec 32`, `BitVec 64` | One batch per nominal |

For a candidate interpretation, `Header.linked_iff` reduces the law
at every type assignment to the initial operator for that single head.
`Header.inputs_iff` gives the corresponding test on permitted primitive
assignments for one job. No term operation or native printer is certified
by a type header.

A batch **anywhere** in the link suffices under `freshReference` or
`pinned` (`fresh_linked`, `pinned_linked`). With no batch, constrain the
incoming operator explicitly. The [kernel examples][num-tests] construct
a target model on each profile for all nine headers and a client of
`Num.int32`. For `type natural` alone, they exhibit an admitted model
with point 1 for the same exported head under any installation policy.

#### Num_extra signatures without an Isabelle implementation

For [these four declarations][num-extra-source], the selected target
determines whether there is an operation to interpret.

| Target | Whole callback | Obligation |
| --- | --- | --- |
| HOL4 | `Library.Numbers.Installation.reader p inc` | The canonical export refers to a checked incoming operation. Its reference equation requires that slot to have the designated meaning. |
| Isabelle/HOL | [`NumExtra.reader`][num-extra-laws] | The source type and full publication match `Numbers.Sites.unavailable`. Both runtime channels are vacant. The transition is the identity. |

The names are `naturalOfString`, `integerDiv_t`, `integerRem_t` and
`integerRem_f`. For bundles lacking the second check, use
`B.union (Bundle.ofInstall Standard.Denotation.Whole.NumExtra.reader)`.
The target comes from the active rules. A later competing declaration
or printer prevents acceptance. `Header.recorded` recovers the
numerical catalogue rule. For a scheduled job, `Header.registered` places
its signature in the final registry. Given separation, which a successful
source link checks, `Header.absent` excludes both callable values
and numeric families throughout the link. Every incoming interpretation
is preserved. No foreign equation is required for these unavailable
signatures.

See the [comparison of the target operations](lem-numbers.md#operations-available-only-in-hol4)
and the [kernel examples][num-extra-tests] for a client call accepted
only on HOL4.

#### Remaining supply laws

These callbacks leave other supply laws to their subject contracts.

- Arbitrary foreign implementations and printer tokens need independent
  specifications. Varying indexed families need an operator law at all sizes.
- For [simultaneous recursion](lem-recursion.md#original-bodies-of-simultaneous-groups),
  `Written.assignment_iff` uses the checked rows, standard data and lists
  and totality at the preceding model. `Cut.recursive_iff` tests the
  recomputed table on every input that can pass the suffix. Freezing
  a table computed from different imports can violate those equations.
  [Nominal groups](lem-datatypes.md#complete-recursive-operands-and-primitive-assignments)
  and [inductive relations](lem-indreln.md#whole-declaration-coverage)
  have their own assignment theorems.
- The qualified callback supports ordinary terms and the separate and
  grouped class rules. Use `Classes.Reconstruction.Whole.Lexical.install`
  for structured formals and inline expansions. Apply `qualifiedWith_iff`
  to its matching law. The client supplies independent meanings for the
  added forms and proves `Realizes` on the preceding globals. This
  obligation excludes the new symbol. `Lexical.realizes` discharges it
  at the designated runtime. [Instance methods][class-declarations]
  have a separate certificate.

[class-inputs]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Models.lean
[class-declarations]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/Thms.lean
[library-bundle]: ../../../Silmaril/Logic/Lem/Library/Whole/Defs.lean
[num-extra-laws]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/NumExtra/Thms.lean
[num-extra-tests]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/NumExtra/Tests.lean
[num-extra-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num_extra.lem#L16-L78
[num-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L123-L217
[num-laws]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/NumTypes/Thms.lean
[num-tests]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/NumTypes/Tests.lean
[whole-laws]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Thms.lean
[whole-read]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Read.lean
[whole-defs]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Defs.lean
[whole-claims]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Meaning.lean
[component-tests]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/ComponentTests.lean
[whole-tests]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Tests.lean

## Reproduce the checks

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Standard +Silmaril.Logic.Lem.Standard.Tests +Silmaril.Logic.Lem.Standard.Abstract.Tests +Silmaril.Logic.Lem.Standard.TheSpec.Tests +Silmaril.Logic.Lem.Standard.GenericCompare.Tests +Silmaril.Logic.Lem.Standard.Examples.Thms +Silmaril.Logic.Lem.Standard.Denotation.Tests +Silmaril.Logic.Lem.Standard.Denotation.RecursiveTests +Silmaril.Logic.Lem.Standard.Denotation.Source.Tests +Silmaril.Logic.Lem.Standard.Denotation.Whole.Tests +Silmaril.Logic.Lem.Standard.Denotation.Whole.ComponentTests +Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes.Tests +Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra.Tests'
```

The [mixed regressions][tests] exercise both targets, fresh and incremental
linking, admission failures, shadowing, dictionaries and typed replacements.
For the unchanged sources at [Lem 3802cb0][pin], see the
[shared corpus audit](lem.md), its [replay script][coverage] and the
[coverage of the proofs](lem-coverage.md). A blocked dependency
can prevent a root from reaching its own declarations.

The [interpreter-only module][replay] reuses the
[predicate and number supplies][supply]. Build `tests.lem.library.numbers.Logical`
and then `tests.lem.standard.Logical` on the same Lean search path.
In the `Silmaril.Logic.Lem` namespace use
`Standard.linkSources t sources (profile := Tests.Standard.mathematical t)`
to inspect a link. `Tests.Standard.mathematical_eq t` proves equality of
the whole profile with `Standard.mathematical t` for every target.
The external names in these test modules have no runtime implementations.
**Count claims without running them.** A check that forces a mathematical
operation cannot use this replay method.

[api]: ../../../Silmaril/Logic/Lem/Standard.lean
[basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L198-L204
[cmp]: ../../../Silmaril/Logic/Lem/Standard/GenericCompare/Thms.lean
[cmp-tests]: ../../../Silmaril/Logic/Lem/Standard/GenericCompare/Tests.lean
[client]: ../../../Silmaril/Logic/Lem/Standard/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Standard/Thms.lean
[carriers]: ../../../Silmaril/Logic/Lem/Standard/Carriers.lean
[dispatch]: ../../../Silmaril/Logic/Lem/Standard/Dispatch.lean
[views]: ../../../Silmaril/Logic/Lem/Standard/Views.lean
[example]: ../../../Silmaril/Logic/Lem/Standard/Examples/Thms.lean
[tests]: ../../../Silmaril/Logic/Lem/Standard/Tests.lean
[pin]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library
[fields]: ../../../Silmaril/Logic/Lem/Library/Numbers/Fields/Defs.lean
[supply]: ../../../tests/lem/library/numbers/Logical.lean
[fallback]: ../../../Silmaril/Logic/Lem/Directives/Linker/Fallback/Standard.lean
[description]: ../../../Silmaril/Logic/Lem/Library/Structural/Description.lean
[collections]: ../../../Silmaril/Logic/Lem/Library/Collections/Catalog/Logical.lean
[coverage]: ../../../tests/lem/coverage.py
[replay]: ../../../tests/lem/standard/Logical.lean
[description-targets]: ../../../Silmaril/Logic/Lem/Standard/Description.lean
[hol-choice]: ../../../Silmaril/Logic/Lem/Library/Structural/Description/HOL4/Thms.lean
[the-spec]: ../../../Silmaril/Logic/Lem/Standard/TheSpec/Thms.lean
[the-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function_extra.lem#L41
[the-test]: ../../../Silmaril/Logic/Lem/Standard/TheSpec/Tests.lean
[source-laws]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Source/Thms.lean
[source-clauses]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Source/Defs.lean
[source-read]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Source/Read.lean
[source-tests]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Source/Tests.lean
