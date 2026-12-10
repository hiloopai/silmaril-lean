# One native pre-filter observation of the prefixed global reader

[Raw packet and manifests](../../tests/cerberus/fixtures/prefix-v1) ·
[Local overlay](../../tools/cerberus-bmc/prefix-v1.patch) ·
[Lean replay test](../../tests/cerberus/BmcObservedPrefix.lean) ·
[Theorem](../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Observed/Thms.lean)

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

The [C fixture](../../tests/cerberus/fixtures/global-reader-branch.c) is unchanged.
At the [post-pass Core handoff][driver], before [typechecking][type], an opt-in
local harness wraps the sole nullary reader in a strong sequence discarding
unit. The bound positive Store uses signed int, the actual global symbol, a
specified loaded 18, NA order and synthetic location `prefix-18`. The prefix
is constructed in Core. It is not attributed to C elaboration. The process
typechecked the wrapped file, selected read_g and ran without sequentialisation.

The [runner](../../tools/cerberus-bmc/capture-prefix.sh) gives the complete
patch order, flags, relative filenames, environment and timeout. Start from
a local git mirror containing the pin. The runner extracts a fresh archive,
builds locally, runs twice in separate directories and compares the five
streams with each other and the committed bytes. It never modifies the mirror.
The build used Debian 13.7 x86-64, GCC 14.2.0, opam 2.3.0 and the recorded
[package versions](../../tests/cerberus/fixtures/prefix-v1/versions).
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
  are no then yes. The sidecar decoder separately checks the 14-edge
  same-thread projection. Neither sorting nor deduplication is applied to po.

## Proof boundary

`Observed.check` constructs `Match q a b r` on a decoded reader partition.
It compares ordered sites, supplied IDs, visits, the entire renamed cache
and raw reader order against independent source traversals. The kernel
theorem `Observed.association` uses the [earlier inventory and replay][replay]
to derive injective native and local ID columns, equality to the producer's
ordered IDs and po under the path-induced renaming, and the local activity
mask (prefix active, comparison active, b, !b, result active).
It never treats an aid as a rank or an effect UID.

The [executable Lean test](../../tests/cerberus/BmcObservedPrefix.lean)
decodes these particular bytes and constructs the certificate for both bits.
The packet parsing, joins, SSA checks and negative controls are executable
checks, outside the kernel theorem about a matched partition. They reject
lost, redirected and mis-scoped virtual paths, omitted inactive rows,
reversed guard pairs or edges, and duplicated cache writes. They do not
prove observer fidelity, uninstrumented native equivalence, generality over
invocations, scheduler coverage, RF, model decoding or solver correctness.
In particular the expected latest-writer explanation for each load remains
a separate execution and memory-model obligation.

```bash
lake build --wfail +Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Audits \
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
[replay]: ../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Replay/Thms.lean
