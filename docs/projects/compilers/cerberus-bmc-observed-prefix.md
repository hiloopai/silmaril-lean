# One native pre-filter observation of the prefixed global reader

[Raw packet and manifests](../../../tests/cerberus/fixtures/prefix-v1) ·
[Local overlay](../../../tools/cerberus-bmc/prefix-v1.patch) ·
[Lean replay test](../../../tests/cerberus/BmcObservedPrefix.lean) ·
[Theorem](../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Observed/Thms.lean)

The first process of a clean release build of Cerberus
[`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`][pin] supplied seven actions
to [`mk_preexec`][cut]. The gzip files preserve that process's output bytes.
The following table is a derived view. Paths are effect children from an
owner root, with child 0 for a registered run or save body. Both owners
have digest `12a4a8b95f573cba0ba5597d7def89b1`. The complete symbols,
descriptions and rich source positions are in the packet.

| Owner | Path | UID | Aid | Source → supplied | Tid | Pointer AST | Payload AST | Guard AST |
|---|---|---:|---:|---|---:|---:|---:|---:|
| global g 483 | 0 | 1 | 0 | Create → unspecified Store | −1 | 391 | 420 | 1 |
| global g 483 | 1.1.0 | 10 | 1 | initializer Store (17) | 0 | 206 | 430 | 1401 |
| reader read_g 484 | 0.0 | 106 | 2 | prefix Store (18) | 0 | 205 | 431 | 1 |
| reader | 1.0.0.0.0.0.0.0.0.1 | 121 | 3 | comparison Load | 0 | 199 | 432 | 1401 |
| reader | 1.0.0.1.1.0.0.0.1.0 | 503 | 4 | negative yes Store (23) | 0 | 163 | 562 | 1329 |
| reader | 1.0.0.1.1.1.0.0.1.0 | 696 | 5 | negative no Store (31) | 0 | 143 | 604 | 1350 |
| reader | 1.0.1.0.0.0.1 | 886 | 6 | result Load | 0 | 383 | 625 | 1317 |

Parenthesized integers describe source values. The prefix has a direct
specified literal. The other store terms include conversions. The condition
operand UID 493 at effect UID 492 has term 170 and guard pair [170,623],
where 623 is its negation. Those are distinct from the final masked guards.
The source replay compares 18 with 17 and chooses false. Both stores remain
in the supplied list. The separate action map has rewritten their polarities.

## What was run

The [C fixture](../../../tests/cerberus/fixtures/global-reader-branch.c) is unchanged.
At the [post-pass Core handoff][driver], before [typechecking][type], an opt-in
local harness wraps the sole nullary reader in a strong sequence discarding
unit. The bound positive Store uses signed int, the actual global symbol, a
specified loaded 18, NA order and synthetic location `prefix-18`. The prefix
is constructed in Core. It is not attributed to C elaboration. The process
typechecked the wrapped file, selected read_g and ran without sequentialisation.

The [runner](../../../tools/cerberus-bmc/capture-prefix.sh) gives the complete
patch order, flags, relative filenames, environment and timeout. Start from
a local git mirror containing the pin. The runner extracts a fresh archive,
builds locally, runs twice in separate directories and compares the five
streams with each other and the committed bytes. It never modifies the mirror.
The build used Debian 13.7 x86-64, GCC 14.2.0, opam 2.3.0 and the recorded
[package versions](../../../tests/cerberus/fixtures/prefix-v1/versions).
With system build tools, GMP development headers, pkg-config, Python 3,
cmake and opam available, one way to prepare a fresh switch is

```bash
git clone https://github.com/rems-project/cerberus.git /tmp/cerb-pin
git -C /tmp/cerb-pin checkout --detach b3e11ea334e95359907d4abf9194f0e7fedc6c6a
opam switch create prefix-bmc ocaml-base-compiler.4.14.1
eval "$(opam env --switch=prefix-bmc)"
opam install z3.4.13.3 dune.3.23.1 lem.2026-05-01 angstrom.0.16.1 zarith.1.14
(cd /tmp/cerb-pin && opam install --deps-only ./cerberus-lib.opam ./cerberus-bmc.opam)
tools/cerberus-bmc/capture-prefix.sh /tmp/cerb-pin /tmp/prefix-new
```

Compare the resulting versions with the manifest as package resolution can
change. The first capture exited 0, produced a graph and finished extraction.
The packet is 2,041,840 bytes before compression, SHA-256
`9e291577436f0e29c9c68b90d60ca8ae47478d441d427fc976f8215f444048ef`.
A second fresh build also reproduced the five files byte for byte. The
executables contain absolute build paths and had different SHA-256s
(`9f14e3d5…` in inputs.sha256 and `9ef385fb…` on rebuild). The installed
runtime and linked library hashes agreed. The manifests describe local
inputs, not a hermetic build or proof that these files were loaded.
The preserved stderr reports Z3 4.13.3 rejecting the parameter
`model_compress`. No solver result is used.

## Packet and checks

Each line of `prefix.sexp` is a native observer record. Preserve line order.
The final record is written and closed **before** the call to mk_preexec.
The existing typed, provenance, guard and skeleton outputs are separate files.
In particular the skeleton includes the later projection.

* `prefix_v1` records the global body and reader before and after wrapping.
  `prepared`, `Inline` and `SSA` carry the selected symbol and declaration roots.
  The checker erases pure type slots to compare with the input and removes
  only occurrence UIDs to compare the inlined roots with the typed projection.
* `effect` and `pure` are allocations. [Call records][inline] contain actual
  arguments, depth, the typed Fun or IFun returned by lookup, and substitution.
  Lean derives the runtime lookup slice for [bounded admission][bounded]
  by projecting locations and erasing pure type slots in those declarations.
  All four library functions and the implementation hook come from this
  process. Repeated declarations must agree, including conv_loaded_int in
  the typed file. All old call counts are zero with limit 10. The run at
  1.0.1.0.1 (889) checks 0 against 3. Save at 1.1 (982) substitutes its
  default. The virtual pure effect children are 890 and 983 respectively.
* The test independently walks the annotated trees and registered bodies.
  It checks UID entry order, atomic actuals, binder disjointness, substitutions,
  postorder inline and SSA registration keys, and [scoped SSA][ssa] bindings
  and references including retained actuals. The local scanner's 6 global
  and 50 reader calls are compared by permutation of owner, effect path,
  pure path and callee key. Each owner has its own namespace. Retained
  arguments do not count as expansion children. This comparison does not
  equate local alpha-names with native symbols or assume equal scan schedules.
* `ast` stores same-process AST IDs, sort, declaration ID and rendering or
  numeral, and ordered children. The observer retains references to prevent
  ID reuse. The checker joins expression, intermediate, guard and drop writes
  to their uses, reconstructs drop equations and outer-first masks, and
  checks leaf payload references and both load names. A silent sequence
  right child needs no retained mask term. General applications are opaque.
  There is no interpretation of pointer terms or proof of equal addresses.
* `emit` records leaf SSA expressions and singleton emissions. `visit`
  records all 8 global and 56 reader cache writes, including empty writes.
  `map` records updates independently. The cut preserves the supplied list,
  raw po, address/data/control edges, final map and parents. The checker
  consumes the ten global-to-reader edges in reversed Cartesian order,
  then the global internal edge, then the nine replay edges. Control targets
  are no then yes. Neither sorting nor deduplication is applied to po.

## Ordered projection through mk_preexec

[Projection definitions][defs] · [Theorem statements][project] ·
[Pinned implementation][mk]

The prediction uses the pre-stage stream, provenance and checked typed
reader. The test reads the post-stage skeleton **after** predicting. It
uses `SkeletonV1.parse` to read fields without applying the old validation
equations, compares each exported list in order, then separately runs
`validate`. The existing `decode` API still does both parsing and validation.

* `Projection.roles` proves that looking up the last of the recorded writes
  at a supplied ID returns the corresponding ID and thread, also in the
  snapshot. The map key and row ID are checked separately. Every ID needs
  an installation, even for an edge discarded later. The snapshot has
  exactly those keys in any order. The richer certificate checks first
  installations in emission order, repeated positive replacements and
  the final full rows. Among the 22 writes, aid 4 starts negative with
  predicate 1 and ends positive with predicate 1. Its supplied row is
  negative with predicate 1329. Guard masking and map replacement differ.
* `Projection.ordered` uses [the existing ordered filter][filter] and
  [reader composition][reader]. Write C for Create, I for the explicit
  initializer, R for the reader IDs in supplied order, P for their raw
  internal order. The input check requires the raw list
  `cartesian [C,I] R ++ [(C,I)] ++ P`, total endpoints, no parents,
  empty address/data and the two guard-to-arm control edges in P.
  The nested left folds prepend pairs, so I precedes C and the targets
  within each group run backwards. Filtering preserves order and
  multiplicity. Partitioning reads supplied tids. Edge filtering reads
  final map tids and dependency membership uses resolved IDs.
* `Projection.aligned` derives a result of that filter from the pre-stage
  certificate and transports the retained reader IDs, internal PO and
  both control edges to the bounded producer's names. It resolves the
  global Create and Store and every reader site in typed syntax, checking
  the owner, projected source location, form and polarity. Only reader
  sites are renamed to local leaf codes. The internal order comes from
  matching the raw suffix to the replay. Raw control is checked at the
  input, without deriving the native taint traversal.

For this observation the initial partition is `[0]` and ordinary is
`[1,2,3,4,5,6]`. Of the 20 raw edges, the five from 0 to the reader
and (0,1) cross threads and disappear. The exact 14 retained edges are

```text
(1,6) (1,5) (1,4) (1,3) (1,2)
(2,6) (2,5) (2,4) (2,3) (5,6) (4,6) (3,6) (3,5) (3,4)
```

Control stays `[(3,5),(3,4)]` and ASW is empty. The sidecar exports
supplied row metadata and the partition, raw PO/control and projected
PO/ASW/control lists. It omits resolved action objects and projected
address/data. The latter are derived empty. The test checks row ID,
tid, sign and kind, without equating the sidecar guard rendering to an
AST ID. The local comparison selects the no arm, yet aid 4 and its edges
survive. Neither PO nor an AST reference establishes evaluated location
or reads-from. In particular both (4,6) and (5,6) survive. No global
lowering proof, ranked Core or SMT selector adapter is used here.

Regressions distinguish stale snapshot and payload, missing cross-thread
endpoint, wrong stored ID or tid, wrong phase, collisions, omitted inactive
evidence and reordered lists. A consistent nonmonotone aid renaming with
a reversed snapshot succeeds. An extra eligible edge survives the filter
with multiplicity and fails the stricter typed replay comparison.

A [separate sampled model](cerberus-bmc-prefix-model.md) now checks evaluated
locations and selected writers from a fresh process with matching earlier streams.

## Proof boundary

`Observed.check` constructs `Match q a b r` on a decoded reader partition.
It compares ordered sites, supplied IDs, visits, the entire renamed cache
and raw reader order against independent source traversals. The kernel
theorem `Observed.association` uses the [earlier inventory and replay][replay]
to derive injective native and local ID columns, equality to the producer's
ordered IDs and po under the path-induced renaming, and the local activity
mask (prefix active, comparison active, b, !b, result active).
It never treats an aid as a rank or an effect UID.

The [executable Lean test](../../../tests/cerberus/BmcObservedPrefix.lean)
decodes these particular bytes and constructs the certificate for both bits.
The packet parsing, joins, SSA checks and negative controls are executable
checks, outside the kernel proofs over decoded inputs. They reject
lost, redirected and mis-scoped virtual paths, omitted inactive rows,
reversed guard pairs or edges, and duplicated cache writes. They do not
prove observer fidelity, uninstrumented native equivalence, generality over
invocations, scheduler coverage, RF, model decoding or solver correctness.
In particular the expected latest-writer explanation for each load remains
a separate execution and memory-model obligation.

```bash
lake build --wfail +Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Projection.Model.Audits \
  +Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Projection.Audits \
  +Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Audits \
  +Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Calls.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/cerberus/BmcObservedPrefix.lean
scripts/check-layout.sh
git diff --check
```

[pin]: https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a
[driver]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/main.ml#L203-L214
[type]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc.ml#L504-L539
[inline]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L274-L314
[ssa]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L731-L1090
[cut]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5500-L5524
[bounded]: cerberus-bmc-bounded-reader.md
[replay]: ../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Replay/Thms.lean

[mk]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5418-L5460
[defs]: ../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Observed/Projection/Defs.lean
[project]: ../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Observed/Projection/Thms.lean
[filter]: ../../../Silmaril/Cerberus/Bmc/Preexec/ActionMap/Thms.lean
[reader]: ../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Producer/Projection/Thms.lean
