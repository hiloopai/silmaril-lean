# Lem source coverage and library interpretations

Start with the [two-file example](lem-elaboration.md). Parsing a library file,
linking its imports, evaluating its claims and proving them in a target
theory are separate tasks. The [coverage audit][audit] runs the file linker
and the pinned compiler on the same roots for HOL4 and Isabelle/HOL.
For typing before choosing an implementation, see [the source judgment](lem-language.md).
The [language and proof map](lem-coverage.md) gives the hypotheses behind each step.
The [manual display audit](lem-shallow.md#manual-displays-and-the-unequal-length-counterexample)
separates active examples, excluded bodies and modeling limits. It
includes a kernel refutation of the unrestricted `unzip_zip` lemma.

## Link named sources

Import [Standard.Defs](../../../Silmaril/Logic/Lem/Standard/Defs.lean) and select the intended target.
The following example checks two external signatures and uses
them with string literals in a client.

```lean
module
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

open Silmaril.Logic.Lem Elaboration Library

def exampleClient (t : Surface.Target) : Check (List Bool) :=
  (Standard.linkSources t [
      ("use.lem", "open import String Num assert p : natLess (stringLength \"a\") (stringLength \"é\")"),
      ("num.lem", "val natLess : nat -> nat -> bool"),
      ("string.lem", "val stringLength : string -> nat")
    ]).map fun b => b.development.claims.map Claim.run

#guard (exampleClient .hol).toOption == some [true]
#guard (exampleClient .isabelle).toOption == some [true]
```

The basis has no public names. Each specification must resolve in its
source scope before its canonical key becomes available. A client needs a
visible import. Use `Claim.run` for the designated runtime. `Claim.value`
uses the generic model, whose interpretation of the basis can differ.

`Standard.linkSources` retains the parse of the exact sources in
`.source.parsed`, the typed chain in `.development` and the carrier table
in `.prepared`. Use `Standard.linkFiles` for existing syntax trees.
`Standard.linkAfter` keeps the same carriers. If a later file needs
new carriers, [prepare the whole batch](lem-standard.md) before
starting the first file. The default policy supports execution.
Passing `some Standard.fullPredicates` to `linkSources`, `linkFiles` or
`prepare` supplies classical universal quantification for logical
developments, including structural equality on function types.
An independent optional argument `some (Standard.fullReals t)`
supplies the [mathematical real model](lem-standard.md#mathematical-numbers).

The [scalar proofs](../../../Silmaril/Logic/Lem/Library/Standard/Thms.lean)
cover any prepared standard policy. `Adapter.checkedStandardLiteral`
requires a checked expression, matching world rules and carriers, and
a unit, bit, character or string node. The bit equation also holds
when the vector adapter supplied the term. `Adapter.checkedStandardNumeral`
takes a checked number under the prepared rules. It finds the original
class rule and the extension mapping its term to the checked term.
`Adapter.numeralOrigin` recovers an inventory from a projection of the
notes at that frame. [`Classes.Adapter.Converted.denotes`][converted]
then gives the selected dictionary and the application of its conversion
method to the exact payload. Selection concerns the original inventory.
An override can change how a new occurrence is elaborated.
`Adapter.standardShallow` requires a specification job publishing the
primitive, the canonical owner and a typed import at the same key.
It gives the library meaning for every type assignment, including
imports through re-exports. The [kernel replay][std-example] derives
natural-number order for all inputs of a re-exported `Num.natLess`.
These results use the designated runtime.

When another adapter can intercept a declaration, a job alone may
leave its meaning undetermined. Use `Adapter.verifySymbol? plan component
development symbol` from the same header. The component embeds the
prepared rules and basis into the final policy. The checker resolves
the canonical key at its exact scheme and uses the
[saved-body comparison](../../../Silmaril/Logic/Lem/Library/Lists/Inline/Check/Defs.lean)
to compare its body with the library definition in the final frame.
On success the enclosed `Symbol.Realized` proof gives the equation
for every type assignment. Pass it to `Symbol.shallow_eq_at` for a
typed re-export, to `Symbol.hol_iff` for a sorted HOL reference, or
to `Symbol.Realized.map` for a subsequent extension. `Symbol.verify?`
takes just the basis inclusion and world equalities.

This route needs no governance hypothesis. It certifies the runtime
meaning only. Use the [installation theorems](#library-contracts)
to recover a source origin. A missing saved body or a failed comparison
leaves the equation unverified. The comparison can reject extensionally
equal bodies. The [re-export regression][std-example] proves the entire
`Bool.not` function on both selections and rejects a `Num.natLess`
binding of the right type that always returns false.

For a closed claim, [`Standard.Linked.named_targets`][standard-laws]
takes the qualified key and its Boolean observation in the linked claim
list. It gives the named assertion and characterizes its validity in
the source institution and both target institutions, for any HOL4
vocabulary supply. The admissible models reduce to the designated
runtime. A false observation refutes validity under that contract.
For agreement between two separately selected definitions, use the
[joint checks](lem-cross-target.md). Comparing link counts alone
cannot establish that agreement.

## Compose a smaller policy

Use [`Library.Adapter.adapter target base`][adapter] with `Elaboration.Adapter.combine`
on the common carriers `Scalar.types base`. If another component has
already prepared a table `D`, use `Library.Adapter.adapterAt target h`
on `D`, with policy `rules target D` and `h : Scalar.Realizes D`.
Use `Scalar.realizes_types` and `Scalar.Realizes.congr` to carry this
proof through any extension that preserves the eight `Scalar.heads`.

The lower-level `hooks` takes
`Rules.Included` and a faithful `BasisIn` embedding. `Basis.on` fixes
the interpretation before elaboration. Put a comprehensive directive
adapter first if it also handles the library's metadata sites. Keep
the library installer ahead of a general definition adapter for Bool
equations and the three opaque Num heads. [Offline examples][ex] show
composition, typed import continuation with `linkAfter` and rejections.
A class handler can use [applyNumeral][lit] once it has justified a
method of type `numeral -> a`. Its evaluation theorem holds for every
method and payload. The library hooks leave numeric syntax to that handler.

## Reproduce the audit

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Thms +Silmaril.Logic.Lem.Library.Tests +Silmaril.Logic.Lem.Library.Adapter.Tests +Silmaril.Logic.Lem.Library.Basic.Tests +Silmaril.Logic.Lem.Library.Standard.Tests'
python3 -B tests/lem/check.py
python3 -B tests/lem/link.py
python3 -B tests/lem/coverage.py --compiled --logical-prefix --out /tmp/lem-coverage.json
```

The replays require Git, Python 3.10+, Make, OCaml, ocamlbuild, ocamlfind,
Zarith and Yojson. Each accepts an optional local Git repository path.
The scripts fetch [Lem at 3802cb0][lem] into a temporary directory.
Use `--jobs N` to control concurrent reference invocations.
`--compiled` loads the datatype and file checkers built by Lake.
Omit it to use the interpreter throughout. `--logical-prefix` adds
the [kernel proof][basic-replay] of the structural equality import
on both targets. It can take several minutes and over 12 GiB of RAM.
The rest of the audit runs with or without that proof.
The [parser guide](lem-surface.md) records the grammar and hashes of the
[Cambridge manual][cambridge] and the [versioned manual][manual].

The JSON contains the Git revisions, input hashes, summary and one row per
root. Use a clean checkout when recording a baseline. For example, to find the
first diagnostic for each library root, policy and target, run

```sh
jq -r '.roots[] | select(.group=="library") | . as $r |
  ("hol", "isabelle") as $t | ("standard", "logical") as $mode |
  $r[$t][$mode] | [$r.path, $t, $mode, $r[$t].upstream.phase,
    .phase, .file, .line, .message] | @tsv' /tmp/lem-coverage.json
```

- The [driver][driver] reads each original file once. For each root it follows
  top-level import roots to sibling files first, then the library. It records
  direct segmented paths and the discovered closure. No implicit Pervasives
  import is added to a file. The ordinary linker validates the inputs,
  schedules the closure and returns the first diagnostic or typed jobs and
  evaluated claims. Zero jobs can mean every declaration was inactive.
- Schema 3 compares four policies on the same parse. `plain` is
  the ordinary linker. `library` uses the scalar hooks (called
  `standard` in schema 1). `standard` uses the executable Standard
  policy. `logical` adds full predicates. For a batch containing Num
  it also supplies `fullReals` and sets `mathematicalReals`.
  Both use `Prepared.hooks`. The separate noncomputable
  [relation handler](lem-standard.md#carriers-and-dispatch)
  in `Prepared.logicalHooks` is outside this measurement.
  The driver's `staged_eq` and `logical_eq` prove that the corresponding
  results equal those of `Standard.linkFiles`, including errors.
  Carrier preparation can fail before earlier bodies are checked.
- `installations` records source locations, published names, pending
  declarations, aliases, foreign sites and type-only signatures.
  `awaitUndefined` and `confirmsUndefined` distinguish a required empty
  representation from its confirmation. `separated` checks that type-only
  keys occur in neither runtime registry. `rootJobs` excludes dependencies.
- The replay counts all jobs and checks the multiset of claim keys
  against the selected declarations in the reachable files. Executable
  policies record closed Boolean observations in `claims`. The logical
  policy records only keys, kinds and locations in `closedClaims`.
  The [numerical replay's supplies][supplies] are provably equal to
  Standard's classical quantifier and real operations, including
  their values and observations. Attempting to run either in the
  interpreter fails because neither has an external evaluator.
  All policies record universally closed obligations with their
  inferred parameters and term binders in `openClaims`.
- A dependency failure leaves the root untested. The summary separates
  those failures, zero-job successes, false observations, open claims,
  foreign sites and disagreements with reference checking or emission.
- The reference runs the unmodified compiler with `-hol` or `-isa` and
  `-print_env`. The [driver prints the resolved environment][main] after
  typechecking and before transformation. The replay checks the module set
  on success and records emission failures separately. Emission does not
  run either external prover.
- Each root's lexical inventory records selected backend imports, representation
  sites with quoted text, explicitly undefined replacements, opaque types,
  sort constraints, compiler messages, claims, termination and pattern
  directives. `valWithoutBody` means no selected simple binding of the
  spelling or its ASCII alias in the same block. This is a candidate list.
  Destructuring, instances, inherited names and embedded foreign expressions
  need further analysis. Look up dependency inventories by path.
- Manual inputs retain the HTML line and one-based display number. Of 54
  displays, 1–6 and 9–10 are commands or prover output and 24–40 are
  grammar. Templates 15–17 are separate. The other 26 stand alone.
  Eight additional runs combine block 11 (`open import Pervasives`) with
  related displays. Inline prose is outside this sample. The negative suite
  uses the parser replay's prelude and splitting procedure, with valid file
  basenames and one target per run.
- The 283 roots above exclude 23 additional probes.
  Three `prefix` inputs retain Basic_classes through lines 25, 60
  and 78. [Eight `availability` clients][basic-clients] use the whole file. Ten
  `basic_slice` inputs exercise selected original lines and clients.
  `real_slice` retains the original Num line numbers for the
  [real operations and two source definitions][real-examples].
  A separate `obligations` input pairs `assert observation : false`
  with `lemma test : forall f x. f x`. A constantly false function
  refutes the latter at any pointed type.

## Whole-file checkpoint

Use the [compiled checkpoint](../../../tests/lem/checkpoint.py) for a
comparison of the current named-source client with the schema 3 baseline.
It uses the same pinned compiler and prerequisites as the audit above.
The baseline argument is optional. To regenerate the baseline, run
`coverage.py --compiled --out /tmp/baseline.json` in a checkout of
`92ee4f72ea9b593f036eca62f2271077b9ff371d`.

```sh
python3 -B tests/lem/checkpoint.py --out /tmp/live.json --baseline /tmp/baseline.json
jq -r '.blockers[] | select(.policy=="mathematical") |
  [.target, (.paths | length), .phase, .file, .line, .message] | @tsv' /tmp/live.json
```

This replay takes every library and example, every tracked test file
that the reference typechecks for either selection, and the manual and
context groups above. `omittedTests` records the other test files.
The reference can still fail during emission. The original sources
retain their own imports. Contexts combine complete displays and are
counted separately. The run includes no slices, added signatures or
substitute dependencies.

- The [parser comparison](../../../tests/lem/Compare.lean) checks the
  entire location-free AST against OCaml before selecting a target.
  `sha256` identifies the source bytes and `ast.sha256` the agreed
  projection. `participation.active` gives zero-based indices in the
  original declaration list. The checkpoint reads the two selections
  independently from the agreed AST. It compares these indices, the
  source module action count, and the ordered names and kinds of
  claims and theory imports, including nested modules. On a completed
  link it matches the file, kind and qualified name of every open or
  closed claim against that inventory. The summary separates inactive roots,
  roots selecting only module actions and other active roots.
  `with-root-jobs` counts only links with a job from the root itself.
  Metadata counts as a job.
- For Num and String, `scalarBindings` records each primitive's
  signature and both source locations after comparison with the
  pinned compiler. A successful link containing that file must publish the value exactly
  once at its specification. The selected printer site must be
  foreign and publish no value. On a blocked root only the
  signature and lexical sites have been compared.
- Both profiles use `Standard.linkSources`. The mathematical one adds
  [unique description and collections](lem-standard.md#select-mathematical-interpretations)
  to classical predicates and exact reals. The driver's
  `mathematicalSources_eq` proves equality to the named link with
  `Standard.mathematical` for all inputs, using the
  [shared checking profile](../../../tests/lem/standard/Logical.lean).
  By default the replay uses the compiled datatype and file checkers and the
  interpreter for the remaining code. Neither profile runs claims here.
- The comparison checks root and module sets, byte hashes, dependency
  closures and reference decisions. Each target retains its old status.
  `blockers` groups first failures, including preparation errors, by
  target, policy, location and message. A failure in an import can
  conceal later blockers.

### Optional interpretations

```sh
python3 -B tests/lem/checkpoint.py --native --supplements --out /tmp/supplied.json
jq -r '.roots[] | select(.hol.supplied) |
  [.path, (.hol.supplies|join(" ")), .hol.mathematical.phase,
   .hol.supplied.phase, .hol.supplied.file, .hol.supplied.line] | @tsv' /tmp/supplied.json
```

Add `--libraries` to check just the 30 library roots. Add `--tests`
to include the [16 reference-positive tests](lem-positive-tests.md)
alongside those libraries. On Linux,
`--native` asks Lake to compile the Standard checker and its transitive
imports, then loads them as one temporary shared library. The driver and
its mathematical supplies still use the interpreter. The ordinary build
compiles just the datatype and file checkers. The reported links are
observations of Lean code. Neither mode runs a native prover.

`--supplements` keeps both normal results. For each closure containing
one of the modules below, it records the applicable `supplies` and
makes one additional `supplied` attempt with **all** of them. The
summary compares these attempts with the mathematical results at the
**same revision**. The historical `--baseline` comparison still
applies only to the two normal profiles. An absent `supplied` field
means there was no additional attempt.

| Dependency | Supply | Interpretation |
| --- | --- | --- |
| [List_extra](../../../Silmaril/Logic/Lem/Library/Lists/Unfoldr/Defs.lean) | `unfoldr` | A finite trace implies that the returned list equals the trace output. The chosen value outside the termination domain is `[]`. |
| [Machine_word](../../../Silmaril/Logic/Lem/Library/Word/Configuration/Thms.lean) | `widths` | `Configuration.release` provides all 312 declared widths. `lookup_iff` identifies the admitted names and sizes. |
| [Set_extra](../../../Silmaril/Logic/Lem/Library/Collections/Ordered/Thms.lean) on HOL4 | `orderedARB` | Interpret `ARB` at the entire ordered-list function type by the constant empty list. This choice does **not** satisfy the expected enumeration behavior on nonempty sets. |

The [driver](../../../tests/lem/Coverage.lean) uses `Standard.prepare`,
composes the existing declaration adapters on the same carriers and calls
`Elaboration.linkSourcesWith` on the original named sources.
`supplied_eq` identifies the report for every target and batch with
the one using the mathematical definitions. The checker requires
the recursive publication at the original body, the ordered-list
specification and separate printer, and the width declarations at
the sites in the source inventory. Successful importers must also
retain all the Num and String primitive publications.

To check the primitive equations together, run the
[complete import regression](../../../tests/lem/library/primitive_imports.py)
on Linux with the checkpoint prerequisites.

```sh
PYTHONPATH=tests/lem python3 -B -m library.primitive_imports > /tmp/primitives.json
```

Both reference selections must give the same 28-file closure for
`Pervasives_extra`. The test compares every projected AST with the
pinned parser, uses the [combined adapters](../../../tests/lem/library/PrimitiveImports.lean)
with the interpretations above and calls `Adapter.verifyCatalogue?`.
It requires every symbol in `Adapter.symbols` to pass the final body
comparison. That includes 34 Num operations, three String operations,
the six Boolean operations and polymorphic `Assert_extra.failwith`.
The JSON records the source and AST hashes, the link order and all
44 keys. It records an execution of the proof-producing checker.
It contains no kernel proof of success on the entire batch.

The checked declaration of `unfoldr` requires the original arms,
a realized Maybe layout, the pending signature and the checked cons
operation. It gives no unconditional recursion equation. For
`toOrderedListBy`, agreement at every operand requires the target's
arbitrary function to agree with the chosen function at that type.
A job under a union of rules does not by itself prove which rule
licensed it. See [library contracts](#library-contracts) for the
inversion hypotheses. Even when both selections link,
[excluded source bodies](lem-cross-target.md) can prevent a joint link.

### Results with applicable supplies

On the [clean 92-root revision](https://github.com/hiloopai/silmaril-lean/commit/3af0e0835d38089232f9e0fe8a4a1dcadd994a0c)
based on [this checker](https://github.com/hiloopai/silmaril-lean/commit/b231163ebcd7874ad98355cb381aa7b3c96adeed),
all 7,058 declarations and both selections matched the preceding
checkpoint. Pairs show HOL4 / Isabelle. The last two columns take
the supplied result where applicable and the ordinary mathematical
result elsewhere. The executable profile still linked three libraries.

| Roots | Files | Mathematical links | Additional attempts | Additional links | With applicable supplies | With root jobs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Library | 30 | 23 / 24 | 7 / 6 | 6 / 5 | 29 / 29 | 29 / 29 |
| Examples | 12 | 0 / 0 | 10 / 10 | 1 / 1 | 1 / 1 | 1 / 1 |
| Positive tests | 16 | 0 / 0 | 13 / 13 | 3 / 3 | 3 / 3 | 3 / 3 |
| Manual | 26 | 11 / 13 | 1 / 1 | 1 / 1 | 12 / 14 | 6 / 6 |
| Combined displays | 8 | 5 / 6 | 0 / 0 | 0 / 0 | 5 / 6 | 5 / 4 |

Compared with [#10744](#measured-baseline), these mathematical models
gained 15 / 16 library links. With the applicable supplies the gain
was 21 each. No links were lost. The replay requires all 29 libraries
accepted by the pinned compiler to link under these interpretations.
Both selections and the compiler reject
[Transform's unbound alias](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L213).
The [repaired migration trial](https://github.com/hiloopai/silmaril-lean/pull/11061)
is separate.

- The [PPC bitwise module](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/bitwiseCompatibility.lem)
  has seven type-only HOL4 specifications. Isabelle publishes all seven
  values and retains their printers. The checkpoint checks this
  distinction in each successful import. The three linked tests are
  `backends/indreln2`, `backends/types` and `ident_backend/identifiers`.
- Nine examples stopped at [`set_option_map`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefUtils.lem#L37-L39).
  This unsigned set comprehension uses a guard and a partial `Just`
  match. Two HOL4 and nine Isabelle inputs in this group passed
  reference typechecking. A [43-root replay](https://github.com/hiloopai/silmaril-lean/commit/8b77072a974688691a722627c7e52ff6545728bd)
  reproduced every record for the libraries, ten PPC examples and
  three linked tests. It included [the checker for later recursive
  declarations](https://github.com/hiloopai/silmaril-lean/pull/11089)
  and preceded [comprehension inference](https://github.com/hiloopai/silmaril-lean/pull/11107).
- Displays 11 and 12 now import Pervasives and Pervasives_extra with
  zero root jobs. The 4 / 6 inactive standalone displays also have
  zero jobs. Combining display 11 with 8, 18, 22 or 46–47 yields
  root jobs on both targets. Combining it with 19 adds a job on
  HOL4 only. Isabelle selects just an import in the combinations
  with 19 and 23. The reference rejects the combination with 23.

### Results on complete files

The earlier [clean replay](https://github.com/hiloopai/silmaril-lean/commit/2f0cfec1ef23a14f938a454f7bdfb659be76235a)
used the [checker on main](https://github.com/hiloopai/silmaril-lean/commit/3cc1b6bd77e9c638a30058df6c8feb6f051c5b10).
All 92 roots had matching syntax trees. Of 7,058 top-level declarations,
5,550 / 5,496 were active. The pairs show HOL4 / Isabelle.

| Roots | Files | AST declarations | Reference checks | Default links | Mathematical links | With root jobs (mathematical) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Library | 30 | 5666 | 29 / 29 | 3 / 3 | 17 / 17 | 17 / 17 |
| Examples | 12 | 902 | 5 / 12 | 0 / 0 | 0 / 0 | 0 / 0 |
| Positive tests | 16 | 415 | 16 / 16 | 0 / 0 | 0 / 0 | 0 / 0 |
| Manual | 26 | 51 | 12 / 12 | 10 / 12 | 10 / 12 | 6 / 6 |
| Combined displays | 8 | 24 | 6 / 6 | 0 / 0 | 0 / 0 | 0 / 0 |

No links were lost against the [baseline](#measured-baseline).
The mathematical profile gained Either, Function_extra, List, Num,
Num_extra, Set_helpers, Show, Sorting and String on both targets.
The [later replay](#results-with-applicable-supplies) requires these
links, additional mathematical successes and the first four original
clients with the applicable supplies.
Both profiles linked 4 / 6 wholly inactive manual displays, including
2 / 4 rejected by the reference.

On both targets, [List_extra.unfoldr](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list_extra.lem#L161-L168)
blocked 27 mathematical closures, including 10 examples and 12 tests.
The [Set pattern declaration](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L220)
blocked 17, including one example, one test and seven combined displays.
Word and Machine_word had distinct failures. The remaining example
and three tests failed during preparation. The executable profile
needed full predicate equality in 60 closures. These locations
describe this revision. Later changes include
[Set patterns](https://github.com/hiloopai/silmaril-lean/pull/10949)
and [countdown recursion](https://github.com/hiloopai/silmaril-lean/pull/11023).

### Which obligations were checked?

- The [earlier 92-root checkpoint](https://github.com/hiloopai/silmaril-lean/pull/10922)
  gained [Num](lem-numbers.md#powers) and
  [Set_helpers](lem-collections.md#characteristic-functions-and-partial-operations).
  A control with the baseline logical profile at the same revision
  linked Num and lacked the required interpretation of `fold`.
  Num contributes 857 / 861 jobs, including 367 closed assertions
  and all three recursive power definitions. Set_helpers contributes
  four jobs. Finite enumeration and commuting actions suffice for
  independence of fold traversal order.
- String contributes 50 / 49 jobs including 28 closed assertions.
  The two selections publish all 34 Num and three String primitives
  at their original specification sites. The [scalar clients](#client-replays)
  separately compare finite observations with compiled OCaml.
- Function_extra contributes 17 jobs, including 12 closed assertions,
  the specification and printer of `THE` and an open `THE_spec`.
  The [joint replay](lem-cross-target.md) also covers this root.
  The checkpoint requires one type parameter, the exact Eq input and a
  certificate from [`Standard.TheSpec.validate?`](lem-standard.md#checking-the-named-specification).
  The lemma stays in `openClaims` because it is polymorphic.
  `theSpecValidated` reports that the validator returned the named
  obligation with a proof of `.Holds`. It uses full predicates and the
  equations for unique description and `Just` at one Maybe layout.
  It assumes no dictionary laws. The
  [HOL4 printer](lem-structural.md#two-meanings-of-the) has an incompatible type.
- Every successful closure containing List must retain 136 closed
  assertions, 37 open lemmas and one closed lemma,
  [`List.list_update_index`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L786-L787).
  Its fallback uses the inserted element as an index. This fixes
  the element type to `nat` and gives a false equation. The
  [native prover checks](lem-lists.md#native-prover-checks) refute
  that lemma and the open `Sorting.insertBy_1` in both kernels.
  Neither closedness nor successful elaboration establishes validity.

### Client theory imports

The client policy also handles the
[Isabelle library import](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html#L262-L264)
and the [HOL4 relation theory import](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html#L702-L705).
Put the following declarations at file scope in a client.

```lem
open import {isabelle} `$LIB_DIR/Lem`
open import {hol} `set_relationTheory`
```

The [kernel example][std-example] links the two original displays
under their own filenames. Exactly one job is selected on each
target. It is a foreign site with the original name. Both runtime
registries remain empty at every key. The check does not locate a
theory on disk or interpret its declarations. The checkpoint
requires a metadata-only publication for each selected display and
zero jobs for the other selection. It compares
`Library.Adapter.libraryOwners` with all 30 pinned module names.

[`Declaration.clientImports_iff`](../../../Silmaril/Logic/Lem/Library/Adapter/Thms.lean)
applies to the library component at a single top-level name outside
that list. Its open-import rule requires target selection and the
exact singleton for that target. The publication is metadata only
and the frame is unchanged. `theoryImports_library` preserves the
original scoped policy at every listed name.

Relative to the baseline, both profiles gained display 41 for HOL4
and 7 for Isabelle.
Under its standalone filename, [display 43][display43] declares
`Display43.map`. Both profiles still reject this unknown opaque type.
The [explicit client interpretation](lem-shallow.md#supplying-an-opaque-type)
links the unchanged display on both targets. Only the supplemental
checkpoint reports this result.

[display43]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html#L731-L735

## Measured baseline

This run used Silmaril `92ee4f72ea9b593f036eca62f2271077b9ff371d`
and [Lem 3802cb0][lem].
Each pair gives HOL4 / Isabelle counts. The parser replay separately
checks 7,213 declarations and all 369 reachable source productions.
The first seven rows cover the upstream inputs. The final five cover
additional probes. The four rightmost columns count successful links
under each policy.

| Inputs | Roots | Reference checks | Emission failures | Plain | Library | Standard | Logical |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Library | 30 | 29 / 29 | 0 / 0 | 0 / 0 | 3 / 3 | 3 / 3 | 8 / 8 |
| Examples | 12 | 5 / 12 | 0 / 1 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| Other tracked .lem tests | 33 | 16 / 16 | 3 / 2 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| Manual displays | 26 | 12 / 12 | 0 / 0 | 4 / 6 | 4 / 6 | 9 / 11 | 9 / 11 |
| Templates | 3 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| Manual with context | 8 | 6 / 6 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| Type-error snippets | 171 | 0 / 1 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| Basic_classes prefixes | 3 | 3 / 3 | 2 / 2 | 0 / 0 | 0 / 0 | 1 / 1 | 3 / 3 |
| Full-library clients | 8 | 7 / 7 | 5 / 5 | 0 / 0 | 0 / 0 | 0 / 0 | 2 / 2 |
| Basic_classes slice and clients | 10 | 8 / 8 | 5 / 5 | 0 / 0 | 0 / 0 | 3 / 3 | 3 / 3 |
| Real-number slice | 1 | 1 / 1 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 1 / 1 |
| Refutable obligations | 1 | 1 / 1 | 0 / 0 | 1 / 1 | 1 / 1 | 1 / 1 | 1 / 1 |

Under both Standard policies, five manual displays on each target have root jobs.
Display 13 is a module directive, 42 and 44 define Boolean operations,
45 introduces a class and 46 introduces a datatype. The other 4 / 6
successes have no jobs, including 2 / 4 that upstream rejects.

The full [Bool][upbool] (38 jobs), [Debug][debug] (3) and
[Assert_extra][failure] (6) files link on both targets. For the other
27 library roots the executable policy stops at the
[structural equality specification][structural] at line 55.
It lacks full quantification over arbitrary carriers.
The [Eq prefix][basic] through line 25 links, including both ASCII aliases
and the HOL4 theory import. The reference checks all three prefixes and
emits only the one through line 78, which contains the default instance
and both target overrides.

With full predicates, unmodified [Basic_classes][structural],
[Function][func], [Tuple][tuple], [Maybe][maybe-inline] and
[Maybe_extra][fromjust] also link. The Basic_classes closure includes
Bool and has 157 / 152 jobs, 31 / 31 closed claims and 3 / 2 foreign
sites. Tuple has 38 closed claims and three open lemmas on each
target. `openClaims` retains their inferred types and dictionary binders.

Maybe adds 52 jobs. Its closure has 54 closed claims and four open
lemmas. The replay checks that the [inline verifier](lem-structural.md#equations-on-the-allocated-variants)
accepted `fromMaybe d = maybe d id` on line 144.
Maybe_extra adds the ordinary definition of `fromJust` and retains
its selected printer as a foreign site. The [selector equation](lem-structural.md#two-meanings-of-the)
needs agreement with `failwith` on `Nothing` for total printer agreement.

At the baseline revision, the remaining 22 library roots on each
target first stopped at [Num, line 368][num-rec]. The recursive
checker expected a list match. `gen_pow_aux` matches 0, 1 and
`e' + 2`, then recurs on `e / 2`. Eleven examples and 142
negative snippets per selection reached the same blocker.
The remaining example failed to resolve `environment_binding` at
[`caml_typedef.lem`, line 1477][caml-binding] during preparation.

A follow-up at `f4330c07e8903fc9cb1f88717043e07089745720` includes
the [halving rule](lem-recursion.md#a-changing-accumulator-and-a-quotient).
It checked the eight successful libraries again, plus Num, List and
String. All three then reached [Num, line 1507][num-signed] under the
logical policy on each target. `rationalPowInteger` branches on the
sign of its exponent and recurs towards zero. The [power laws](lem-numbers.md#powers)
give the mathematical solution. The later [whole-file checkpoint](#whole-file-checkpoint)
includes the signed recursion rule and checks the whole of Num. The table above excludes
this smaller run. Early failures leave later declarations untested.

Both logical links of the real slice check `realFromFrac` and
`integerSqrt`. All 13 primitive schemes and selected printer sites
agree with those in the original Num file. The slice retains 15 foreign
sites. Executable Standard fails at `realFromNumeral` on line 1545.
Standard uses [mathematical reals](lem-numbers.md#rationals-and-mathematical-reals)
and chooses zero for a negative HOL4 square root.
[The two integer square roots differ](lem-numbers.md#integer-square-roots-on-all-inputs)
even though both links succeed. The original [float heads][real]
have unresolved printers. The audit does not evaluate real functions
or check floating-point agreement.

The raw library inventory contains 253 / 249 candidate bodyless
specifications, 323 / 321 nonempty term replacements, 5 / 5 undefined
replacements and 35 / 14 theory imports. The executable links of the
eight full-library clients all stop in a dependency. Logical linking
reaches each use. It admits equality on functions, ignores OCaml-only
calls and rejects all six live uses at the client line. Upstream
rejects `pairEqualBy` during checking and the five [ordering defaults][defaults]
during emission. The slice preserves the original line numbers and
checks both policies. The replay compares the printed signatures to
all six type-only installations and verifies the five target-specific
confirmations, the inactive `SetType` method and rejection through a
re-exported ASCII alias. Its compiled OCaml client exercises all three
branches of `genericCompare`, including the priority of `LT` when
both predicates return true.

Both parsers reject `renames.lem`, `val_spec.lem` and snippet 143.
Under executable Standard on each target, 142 snippets stop in a
dependency and another 28 fail during carrier preparation. These failures
leave the intended negative cases untested. Only Isabelle accepts snippet 108
upstream. The reference library failure is `transform.lem:213`
(`find_non_pure`). Seven HOL4 examples fail upstream at
`machineDefValue.lem:117` (`lxor`). Isabelle checks `cmm.lem` but
cannot emit its unrestricted comprehension.

## Client replays

The [replay][replay] asks Lem to emit each client for both prover targets.
The [Lean driver][consumer] compares a single standard link with a
continuation from the typed import interface. It records checked
replacements separately from foreign obligations. These additional experiments
have their own `clients` field and do not contribute to the root counts.

- `facade` re-exports unmodified Bool and Debug. Compiled OCaml checks
  all 22 Bool assertions and a client with one true and one false claim.
  The chosen prover bodies of Debug return unit.
- `manual` combines displays 42 and 44 under the module name Bool.
  The dependent assertions are checked against OCaml. The ordinary display
  filenames and their original outcomes remain in `roots`.
- `scalar` selects original lines from [Num][num] and [String][str].
  Each of the 37 bodyless specifications must have a unique selected
  representation and a signature matching the reference environment.
  The report records original line numbers, slice hashes, installed keys,
  metadata and probe results. Four exported functions take two `numeral`
  parameters each. Six input pairs exercise all 34 numeric operations.
  There are 156 Boolean results per target. The other three primitives
  round-trip bytes and measure lengths. The replay compares the designated
  runtime to the generated OCaml functions with the pinned Zarith and
  string helpers and to independently computed expectations. Inputs stay
  within the machine integer range. These slices omit other declarations
  and ordinary Lem imports. They retain the selected HOL4 and Isabelle
  theory imports. This gives 39 / 38 foreign sites, including the two
  signed HOL4 negations handled by the [number printer policy](lem-numbers.md).
  The original inline Numeral class and four instances
  additionally interpret eight typed number literals in four comparisons.
  The tests check their shallow results against compiled OCaml.
- `failure` uses unmodified Assert_extra at two result types. The
  [HOL4 helper][hol-fail] returns `ARB`, the [Isabelle helper][isa-fail]
  declares a constant, and OCaml raises. The replay checks OCaml emission
  only for this client. The chosen total interpretation returns the
  distinguished point of the result type for every message. For example,
  the two client claims at type `bool` evaluate to false. This choice
  does not establish what a particular external interpretation returns.

## Checking the original library union

Run the optional [union gate](../../../tests/lem/library/whole.py) from a
clean checkout with Git, Python 3.10+ and the repository's Lean toolchain.
It builds a temporary shared library. Allow more than 9 GiB of memory
for the certificate traversal and several minutes per selection. Pass an
absolute path to a local Lem Git repository to avoid the network fetch.
Use a new path for `--out`, or omit it to discard the per-job report.

```sh
PYTHONPATH=tests/lem python3 -B -m library.whole --out /tmp/lem-union.jsonl
```

The input is one batch of the 29 original library files emitted at
[Lem 3802cb04](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library).
The gate verifies their bytes against Git. Upstream rejects Transform,
which is excluded before parsing. The [driver](../../../tests/lem/library/Whole.lean)
uses the [shared supplements](../../../tests/lem/standard/Supplements.lean)
and links the same named sources once per target. It requires these
counts and zero declined rows, with consecutive job indices in dependency
order and no exceptions by job name.

| Selection | Definitions | Claim matrices | Installations | All jobs |
|---|---:|---:|---:|---:|
| HOL4 | 173 | 1,289 | 2,410 | 3,872 |
| Isabelle/HOL | 172 | 1,287 | 2,357 | 3,816 |

For each selection the JSONL contains the per-site `ReaderAt.report`
followed by a separate flag for `ReaderAt.readBuild?` on the same build.
The latter must return a certificate. That traversal retains expression
readings and checks existence of the matching installation trees. The
output records success, without serializing the certificate or reducing
the batch in the kernel. Neither check evaluates claims, supplies
foreign printer semantics or proves agreement of the two targets.
The mathematical profile includes release widths and unfoldr with an
empty list off domain. HOL4 also supplies an empty ordered list, which
enumerates only the empty set.

To reproduce the baseline at [85c009c21a](https://github.com/hiloopai/silmaril-lean/commit/85c009c21a06783fad3e279fe7271f59449eaa14),
keep the driver outside that revision's clean worktree. Its imports
and Lake builds then resolve in the pinned worktree.

```sh
gate="$PWD/tests/lem/library/whole.py"
git worktree add --detach ../lem-union-base 85c009c21a06783fad3e279fe7271f59449eaa14
(cd ../lem-union-base && PYTHONPATH=tests/lem python3 -B "$gate" --out /tmp/lem-union-base.jsonl)
```

## Library contracts

For original libraries, import [`Library.Whole.Supplied`][lib-supplied].
Given the setup `c` that linked the files, choose a witness
`a : Library.Whole.Supplied c.prepared c.rules`.

| Containing policy | Witness |
|---|---|
| Standard | `.standard p` |
| Ordered on HOL4 | `.ordered p arb` |
| Unfoldr over Standard | `.unfoldr p` |
| Unfoldr over Ordered on HOL4 | `.overOrdered p arb` |

`Library.Whole.Supplied.reader c a` derives the allocation, description
and recursion premises for those rules and uses the actual hooks.
`Supplied.install_iff` limits additional matches to recursive groups
and the HOL4 `Set_extra.toOrderedListBy` specification. Each needs the
corresponding checked transition. The first uses the [pinned recursive
input law][lib-rec-input]. The second checks the exact [ordered slot][lib-ordered-input]
through the outer rules. Neither a global termination proof nor a finite
enumeration law follows. The [kernel example][lib-supplied-test] reads
both sites with arbitrary off-domain and ordered functions.

For explicit components, use `Library.Whole.bundleWith p inc hooks back desc`
and pass the result to `Bundle.readerWith` at the same component and hooks.
[Library.Whole.reader][lib-reader] reads an existing
`Indreln.Source.Comparison.Setup` with its own hooks and carriers.
For the two supplements used on the original library, obtain
`back : Supplement.PreservesAllocations c.prepared.rules c.rules`
from `Supplement.unfoldr p.rules` on Isabelle or
`(Supplement.ordered p arb).trans (Supplement.unfoldr _)` on HOL4.
This premise applies only to type groups and numeric publications.
For `Function_extra.THE`, use `Library.Whole.preservesDescription` on
the corresponding `CrossTarget.Scheduled.SpecPolicy`. Collection
specifications cannot shadow THE. Its input law uses
`Development.freshReference` to fix the fresh operation and carriers.

Both readers use the Basic and Boolean checks in the shared component.
Given the original build `b`, set `R := Library.Whole.Supplied.reader c a`
or, for an explicit component, `R := Library.Whole.reader c back desc`.
`R.report b rfl rfl` inspects every job, including those after a decline.
Given a proof `h` that all rows passed, use
`R.certificate b rfl rfl ((R.report_all b rfl rfl).symm.trans h)`
to recover a tree and its matching law. A component or supplement
can decline even when the program links. For [varying primitive
inputs](lem-coverage.md#varying-primitive-inputs), `Certificate.justified`
requires a law for each matched installation under the chosen policy.
A union of meanings must hold for every applicable authorization on
the same operand trees. Reading a claim recovers its original typed
matrix independently of its truth.

The [kernel regression][lib-mixed] includes a false assertion and
checks the two plain Function definitions at pending ASCII aliases
with the existing [directive template laws][lib-templates].

- [Basic.Installation.atInstallation?][basic-check] requires the visible
  polymorphic equality specification, publication and exact single
  definition over the component's predicate symbol. The checker never
  calls the predicate quantifier. At any such scheduled occurrence,
  [`linked_iff` and `target_iff`][basic-install] characterize equality
  on every carrier. Assuming the data operations and either admission
  or the compiled defining equations, the final comparison recognizes
  equality iff the incoming quantifier agrees with full quantification
  on every predicate `fun k => if k x then k y else true`.
  `Binding.agrees_of_full` suffices for that premise.
  `designated` discharges it in the runtime. Neither equality
  dictionaries nor target printer equations are required.
- [`Basic.Installation.Pair.check?`][basic-check] reads the same scoped
  header for [`pairEqualBy`][pair-decl]. It checks the full type-only
  publication, vacancy of both runtime tables and the identity
  extension on HOL4 and Isabelle. [`Pair.declaration`][basic-install]
  recovers the original Basic rule. At a scheduled occurrence,
  `Pair.recorded` locates the signature in the final registry and
  `Pair.absent` excludes a value or numeric family at the key in every
  prefix of a separated build. The componentwise algorithm
  [`pairBy`][basic-ops] is separate from this declaration.
- [Source rules][source] require exact owner, spelling and scoped scheme
  for every external. [Bool equations][equations] require the pending
  signature, matching alias and selected body. For a table with distinct
  formals and no ambient constructors, each input must hit a winning
  source row with the expected result. The other path checks lowering in
  the preceding runtime and tests every Boolean input.
  `Symbol.booleanBody` uses conditionals and literals on the world's
  data symbols. `Symbol.realizeBoolean` proves the exact equation using
  the matching rules and scalar carrier equality. The body itself
  reduces without a carrier cast. Use the [joint Bool
  replay](lem-cross-target.md#limits-and-checks) with `--kernel-bool`
  to certify both links, all six original installations and the 22
  observations per selection on the original file.
  [Boolean.load][bool] additionally checks the ordered adjacent spec/body
  pairs of the standalone Bool file. Its [source and resolution
  theorems][bool-laws] apply to that separate checker.
- [Boolean.Installation.reader][bool-reader] accepts a selected plain or
  inline function in its actual scope. Compose it with
  `Reconstruction.Whole.ReaderAt.union`. It checks the pending scheme,
  ASCII alias, distinct Boolean parameters, publication and exact single
  definition over `w.data`. The [operand][bool-operand] retains the
  original match scrutinee and resolved literal rows, or the application
  of lexical negation to infix equivalence in `xor`. Other source shapes
  can link without passing this reader. The directive reader handles the
  separate pending alias jobs.
  [`Table.first_iff`][bool-install] excludes fallback results.
  `Binding.restored` gives the saved function at standard data operations
  and the written result under the operand's own dependencies.
  `inputLaw` supplies the corresponding `Standard.Denotation.Whole`
  law on the same trees for any installation policy.
  `checked t (sites b.files) = Boolean.ops` suffices for `complete`.
  With all six sites, `joint` discharges both dependencies of `xor` in
  every admitted interpretation with `HasData`. `designated` supplies
  that law at runtime. `target` needs the compiled defining equations
  and `HasData` in the target reduct. `Justified.value` equates each
  chosen operand with the final export at every input. These results
  impose no law on assertions, printer text or the unnamed Bool basis.
  Run `lake build --wfail +Silmaril.Logic.Lem.Library.Boolean.Installation.Tests`
  for kernel checks including a mixed history with a false claim.
- [Adapter.installed][adapter-laws] takes a development with the standalone
  library rules and a named installation in its file jobs. It gives the
  origin and exact interpretation of the key in the final runtime.
  Under a combined policy, `installedIn` requires `Governed` for that
  scope, declaration and publication. Every applicable declaration rule,
  including those with premises, must entail the library rule there.
  `Rules.Included` alone works in the other direction. When the library
  derivation itself is available, use `Declaration.named_after` with
  the extension from its result to the final world.
- `installedSymbol` takes that same governance proof, membership of the
  installation job for the expected publication and the canonical owner
  and spelling. Catalog keys are provably unique. The result supplies the
  origin and realization of that specific symbol. With a [shallow][shallow]
  value at its scheme and key, `Symbol.shallow_eq` gives the native
  equation at every type assignment. Use `shallow_eq_at` with the carrier
  equality for a prepared table. The [offline examples][ex] prove that a
  re-export and a separately linked call of `String.stringLength` compute
  byte-list length on arbitrary inputs.
- `checked_literal` recovers the [literal equations][lit] in every
  environment under the library policy. `checkedLiteralIn` additionally
  requires `GovernedLiteral` for the reserved node under a shared policy.
  Both governance conditions compose by `union`. `Literal.map` and
  `Symbol.Realized.map` preserve the equations across linker extensions.
- `Symbol.hol_iff` takes realization and lookup at that key. It
  characterizes the sorted HOL value at every type instance.
  [Adapter.hol4_run_iff and Adapter.isabelle_run_iff][targets] identify
  satisfaction of a closed linked claim in the induced target models with
  its runtime Boolean result. No premise asserts the claim is true.
- Module renames, selected library replacements and the theory imports
  in Assert_extra, Basic_classes, Num and String are retained as metadata
  jobs. `Declaration.imports_iff` characterizes the selected open imports
  by exact scope, target and ordered names. The published metadata adds
  no symbols and the frame is unchanged. Replacement checks use
  the resolved key, scheme and directive operand rules. Foreign text
  supplies no evidence of a definition or of backend agreement.
- The [initial scalar heads][initial] are unqualified. `Num.natural`,
  `Num.int` and `Num.integer` are distinct opaque heads. Naturals subtract
  with truncation. Both signed types are unbounded in this prover profile.
  Characters are bytes, and parsed strings use their decoded UTF-8 bytes.
  A code above 255 fails. The numeral payload is distinct from a source
  number, which requires a [Numeral instance][literals].
- [Scalar equations][scalar-laws] cover arbitrary type assignments and
  environments over the designated carriers. The [target theorems][targets]
  give exact Boolean results and characterize the translated integer test
  `x - y < 0` by `x < y` for all natural inputs. They use the induced
  models and any HOL4 vocabulary supply. No external prover execution,
  compiler correctness or universal validity for arbitrary primitive
  interpretations follows.

## Logical comparisons

[Basic_classes](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L44-L66)
uses structural equality even on functions. [Library.Basic.hooks](../../../Silmaril/Logic/Lem/Library/Basic/Defs.lean)
takes inclusion of `Basic.rules t` and an optional full quantifier in
the initial basis. A qualified specification at the original scheme
selects a Leibniz equality term. The checker constructs the term from
symbol maps without executing the quantifier. Neither infix token
replaces the definition. The model used to interpret arbitrary predicates
is classical. A missing quantifier is diagnosed at installation.

[Basic.installed](../../../Silmaril/Logic/Lem/Library/Basic/Thms.lean)
takes membership of the structural installation and governance of that
publication, including rules with expression premises. It gives the
scoped specification and the law in the final world. `Op.Realized.shallow`
uses a typed import at that key. The [kernel replay](../../../Silmaril/Logic/Lem/Library/Basic/Tests.lean)
checks a function-valued client on both targets with the quantifier
abstract, then proves the re-exported equality law on `Nat → Bool`.

For Standard, `Linked.structural` needs the structural specification
job and its Basic_classes scope. The optional [pinned proof][basic-replay]
checks these and a typed public import by kernel reduction for the
unmodified Bool file and the entire [Eq section][structural].
`linkSources_of_files` transports the certified parse and link back
to the named texts. The conclusion gives an actual successful logical
link and an import whose result is true exactly on equal inputs, for
every pointed type assignment. The report sets `logicalImport` on
the prefix only after both kernel checks pass. The proof uses the
classical model directly and is independent of the interpreter driver.

The upstream typechecker rejects active calls to
[`pairEqualBy`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L312-L324)
as unbound on both targets. `Basic.pairSite` records the original
parameter names and type at the canonical key. It adds no prover
value and requires no empty directive. In contrast, each of the five
[ordering defaults][defaults] has an explicit empty representation.
The [common linker theorems](../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Thms.lean)
recover the source specification and require confirmation for any
signature marked `awaitUndefined`.

`Basic.unavailableImport` applies to any linked policy. It requires a
type-only installation in the file jobs, separation of those keys from
both runtime tables and public resolution to the installed key. It
excludes a shallow value at **every** scheme.
`Standard.linkSources_separated`, `linkFiles_separated`,
`Prepared.start_separated` and `linkAfter_separated` supply separation
for successful calls of the corresponding entry points. The [kernel test][std-example]
excludes an import for a re-export of the alpha-renamed pair signature on
both targets, with an OCaml-only use in the importing module.
The separate Core term
`Basic.pairBy` satisfies `pairBy_law` for any two comparators. Instance
selection and agreement of a custom comparator with equality require
additional evidence.

## Related developments

| Source need | Interfaces and remaining integration |
| --- | --- |
| File order, names and rank-one schemes | [Surface](lem-surface.md), [linker](lem-elaboration.md), [inference](lem-inference.md) |
| Primitive values and printers | [Numbers](lem-numbers.md), [collections](lem-collections.md), [agreement across targets](lem-cross-target.md) |
| Pervasives, overloads and foreign definitions | [Classes](lem-classes.md), [directives](lem-directives.md), explicit model agreement for replacements |
| Constructors, records, lists, vectors, lengths and cases | [Core](lem-core.md), [datatypes](lem-datatypes.md), [patterns](lem-patterns.md), [lengths](lem-numeric.md), [sugar](lem-sugar.md) |
| Recursive and relational source groups | [Recursion](lem-recursion.md), [indreln](lem-indreln.md), group admission and termination or monotonicity evidence |
| Consequence and models | [HOL specialization](lem-targets.md), [HOL4](logic-hol4.md), [Isabelle/HOL](lem-isabelle.md) |

[audit]: ../../../tests/lem/coverage.py
[driver]: ../../../tests/lem/Coverage.lean
[bool]: ../../../Silmaril/Logic/Lem/Library/Boolean/Defs.lean
[lib-supplied]: ../../../Silmaril/Logic/Lem/Library/Whole/Supplied.lean
[lib-supplied-test]: ../../../Silmaril/Logic/Lem/Library/Whole/SuppliedTests.lean
[lib-rec-input]: ../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Inputs/Read.lean
[lib-ordered-input]: ../../../Silmaril/Logic/Lem/Library/Collections/Installation/Thms.lean
[lib-reader]: ../../../Silmaril/Logic/Lem/Library/Whole/Defs.lean
[lib-mixed]: ../../../Silmaril/Logic/Lem/Library/Whole/Tests.lean
[lib-templates]: ../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Thms.lean
[basic-check]: ../../../Silmaril/Logic/Lem/Library/Basic/Installation/Defs.lean
[pair-decl]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L316-L321
[basic-ops]: ../../../Silmaril/Logic/Lem/Library/Basic/Operations.lean
[basic-install]: ../../../Silmaril/Logic/Lem/Library/Basic/Installation/Thms.lean
[bool-reader]: ../../../Silmaril/Logic/Lem/Library/Boolean/Installation/Defs.lean
[bool-operand]: ../../../Silmaril/Logic/Lem/Library/Boolean/Installation/Operand.lean
[bool-install]: ../../../Silmaril/Logic/Lem/Library/Boolean/Installation/Thms.lean
[bool-laws]: ../../../Silmaril/Logic/Lem/Library/Boolean/Thms.lean
[scalar-laws]: ../../../Silmaril/Logic/Lem/Library/Scalar/Thms.lean
[targets]: ../../../Silmaril/Logic/Lem/Library/Thms.lean
[cambridge]: https://www.cl.cam.ac.uk/~pes20/lem/built-doc/lem-manual.html
[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html
[main]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L404-L473
[upbool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem
[num]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem
[str]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/string.lem
[initial]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/initial_env.ml#L65-L93
[literals]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L907-L938

[adapter]: ../../../Silmaril/Logic/Lem/Library/Adapter/Defs.lean
[converted]: ../../../Silmaril/Logic/Lem/Classes/Adapter/Thms.lean
[std-example]: ../../../Silmaril/Logic/Lem/Library/Standard/Tests.lean
[standard-laws]: ../../../Silmaril/Logic/Lem/Standard/Thms.lean
[shallow]: ../../../Silmaril/Logic/Lem/Shallow/Defs.lean
[ex]: ../../../Silmaril/Logic/Lem/Library/Adapter/Tests.lean
[adapter-laws]: ../../../Silmaril/Logic/Lem/Library/Adapter/Thms.lean
[equations]: ../../../Silmaril/Logic/Lem/Library/Adapter/Equations.lean
[source]: ../../../Silmaril/Logic/Lem/Library/Adapter/Source.lean
[lit]: ../../../Silmaril/Logic/Lem/Library/Adapter/Literals.lean
[replay]: ../../../tests/lem/library/consumer.py
[consumer]: ../../../tests/lem/library/Consumer.lean
[debug]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/debug.lem
[defaults]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L160-L195
[basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L7-L24
[failure]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/assert_extra.lem
[hol-fail]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/hol-lib/lemScript.sml#L62
[isa-fail]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L67-L69
[structural]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L55-L78
[basic-clients]: ../../../tests/lem/library/basic.py
[basic-replay]: ../../../tests/lem/library/BasicPrefix.lean
[supplies]: ../../../tests/lem/library/numbers/Logical.lean
[func]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem
[maybe-inline]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L137-L144
[real]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L198-L221
[tuple]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/tuple.lem#L38-L71
[real-examples]: ../../../Silmaril/Logic/Lem/Library/Numbers/Fields/Examples.lean
[num-rec]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L366-L375
[fromjust]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe_extra.lem#L14-L20
[num-signed]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1505-L1511
[caml-binding]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1477
