# Checking and updating the SSA inventory

Use the [source notice](../../../../NOTICES/KrishnaswamiSSA/README.md),
[region map](../../../../regions.toml), [design](../../../design.md)
and [axiom policy](../../../../policy.toml). No upstream checkout
is required to build Silmaril.

## Source results

| Revision of Neel Krishnaswami’s *ssa-v2* | Lean roots replayed with `--fresh` | Local modules | Constant entries | Theorem entries |
| --- | --- | ---: | ---: | ---: |
| `80df7eaef18731316a51ccf036a32b6eb662b033` | `SSA`, `SSA.Std.MetaRewrite` | 496 | 25,761 | 15,655 |
| `f4d0142fc14b788b7cc31f27f23a5ffd5a797fcb` | `SSA` | 499 | 25,908 | 15,743 |
| `d1494333cdbf1412c581fc17c0801ef1df2bce21` | `SSA`, `SSA.Thread.PoolUnbridgeOrder` | 503 | 25,993 | 15,811 |
| `dc2923236a7349a66e9b3a9670d6590f23c112b5` | `SSA`, `SSA.Thread.PoolUnbridgeOrder` | 508 | 26,152 | 15,873 |
| `f28b28f2346deebf0906de388dd946181c52a194` | Combined import of `SSA`, `SSA.Std.EqPoolNoEff`, `SSA.Thread.PoolUnif` | 512 | 26,214 | 15,932 |
| `5728aa744fb48b4b2819c589ea9debe88ba550fe` | Combined import of `SSA`, `SSA.Thread.PoolSloppy` | 513 | 26,314 | 15,972 |
| `7c2ae0a87f4fb7670f38801690d18cbb088e7fb1` | Combined import of `SSA`, `SSA.Thread.PoolSloppyBeside` | 514 | 26,319 | 15,967 |
| `7c4f71df7d2d37d87299cfa0ef091612b0c9bbfd` | Combined import of `SSA`, `SSA.Thread.PoolSloppySplit` | 515 | 26,346 | 15,985 |
| `d2467f273b78838ad496e8458f8c073733d0d560` | Combined import of `SSA`, `SSA.Thread.PoolSloppyMerge` | 521 | 26,537 | 16,112 |
| `2a270df09a4198d494481f6c0ecb2a50b605ac03` | `SSA` | 522 | 26,545 | 16,119 |
| `dd053451293484c13aa1f3975142c444f40af087` | `SSA` | 530 | 26,736 | 16,250 |
| `eedafd05162a627670eb52b5d80b53421d38898a` | `SSA` | 532 | 26,884 | 16,310 |

All built under the source lockfile with Lean 4.34.0, with warnings.
Fresh kernel replay passed. For every constant entry in the indicated
local modules, transitive axiom collection found at most
`propext`, `Classical.choice` and `Quot.sound`. Entry counts include
generated auxiliaries, repeated names and structure projections.
At `dc29232` the second replay used the identical topic tree and
lockfile at `eecd29c`. The `f28b28f` topics and lockfile equal
those at `169a50f`. Building `SSA` and `SSA.Thread.PoolUnif` at
`169a50f` and repeating the axiom audit gave exactly the same
modules, names, kinds and dependencies on axioms. At `6f25f34`
the single `SSA` import gave the same result with the same topic
tree and lockfile.

Two intermediate builds passed a full transitive axiom audit and
**scoped** fresh replay. At `daadfb9` the replay root was
`SSA.Thread.PoolSloppySplit`. At `d313f96` it was
`SSA.Thread.PoolLawGoals`, including the restricted fork–join proof.

At `a71b579` use separate environments for
`SSA.Thread.PoolFreshSim` and the combined imports of `SSA`,
`SSA.Thread.PoolSloppyAbsorb` and `SSA.Thread.PoolUnif2`.
Fresh replay and axiom checks passed in each environment.
Together they cover all 527 local modules with 26,676 entries
and 16,205 theorem entries, counting each module once.

At `98dd29c` the full source import `SSA` fails.
`Thread/PoolBridge.lean` and `Thread/PoolFreshSim.lean`
both define `SSA.Pool.Known.supp_whole` with **different types**.
The former bounds the support of the memory component. The
latter gives support of the whole part. Keep the two statements
distinct. Separate builds, fresh replays and transitive axiom
audits passed for `SSA.Thread.PoolLawGoals` and
`SSA.Thread.PoolSloppyEnd`. The
[comparison through 28edfc9](corrections.md#fork-preconditions-and-choice)
uses the statements at those intermediate revisions. The renamed
result `SSA.Pool.Known.supports_whole` and the original
`SSA.Pool.Known.supp_whole` coexist at `dd05345`. The repaired
aggregate reaches all 529 topics. Its successful replay includes
`SSA.Ref.poolLaw_forkFork`, `SSA.Ref.CEqLab.fixUnif_pool` and
`SSA.Ref.CDerOn.fork_pure` at that revision.

A projection such as `SSA.Ref.PoolThreadLaws.forkJoin` is classified
as a theorem by Lean and **takes the law package as a premise**.
Counting such projections would substantially overstate coverage.

In a clean source checkout, use the following commands from its root.
The last two checks apply to the reference revision. The generator
reproduces `Ref.Sound` byte for byte. Regenerating the link tables
in a disposable copy left the notes unchanged.

```sh
set -eu
test "$(git rev-parse HEAD)" = 80df7eaef18731316a51ccf036a32b6eb662b033
(cd lean && lake build +SSA +SSA.Std.MetaRewrite &&
 lake env leanchecker --fresh SSA &&
 lake env leanchecker --fresh SSA.Std.MetaRewrite)
tmp=$(mktemp)
python3 lean/tools/gen_sound.py "$tmp"
cmp "$tmp" lean/SSA/Ref/Sound.lean
rm "$tmp"
# This generator writes notes in place. Use a disposable checkout.
python3 notes/concurrent/mklinks.py
git diff --exit-code HEAD -- notes/
```

For later revisions use their own checkouts and the indicated roots.
No change to either toolchain, package manifest or upstream source
is needed for the comparison.

## Silmaril results

At `32a2a8ec68296c70bf4324c6233e7931caadcfc6` all **495**
topics from the pinned source have public Silmaril imports,
including the four missed by the original import root.
Use the [complete API](../../ssa-krishnaswami.md) and
[umbrella](../../../../Silmaril/SSA/Krishnaswami/Thms.lean).
Subdivisions such as `Part1` and independent Silmaril
developments do not add source topics.

| Source groups | Topics | Representative declarations |
| --- | ---: | --- |
| Cat, Iter, Lab, EEC, Trans, Complete | 68 | [`SSA.Eqv.iff_C`, `SSA.LEqv.iff_D`](../../../../Silmaril/SSA/Krishnaswami/Trans/Equivalence/Thms.lean), [`SSA.LEqv.iff_interp`](../../../../Silmaril/SSA/Krishnaswami/Complete/Complete/Thms.lean) |
| Lex, Ord | 33 | [`SSA.Rgn.back_tr`](../../../../Silmaril/SSA/Krishnaswami/Lex/Back/Thms.lean), [`SSA.Ord.Iface.Der.reg_eqv_general`](../../../../Silmaril/SSA/Krishnaswami/Ord/DC2/Thms.lean) |
| Model | 24 | [`SSA.KleisliModel.exists_elgotModel`](../../../../Silmaril/SSA/Krishnaswami/Model/KleisliModel/Thms.lean), [`SSA.raW_par_mono`](../../../../Silmaril/SSA/Krishnaswami/Model/RARefine/Thms.lean) |
| Nom, Dom, Tree, Run, Ghost | 44 | [`SSA.Machine.Triple.frame`](../../../../Silmaril/SSA/Krishnaswami/Run/Frame/Thms.lean) |
| Par, Ref | 70 | [`SSA.Ref.Der.sound`](../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Thms.lean) |
| Seg, Thread | 143 | [`SSA.Machine.TEq.showsFin`](../../../../Silmaril/SSA/Krishnaswami/Thread/PoolBridgeFin/Thms.lean) |
| Conc, Std | 113 | [`SSA.Ref.CDerOn.sound`](../../../../Silmaril/SSA/Krishnaswami/Conc/Sound/Thms.lean), [`SSA.Std.prod_eta`](../../../../Silmaril/SSA/Krishnaswami/Std/MetaRewrite/Thms.lean) |

### Verified at the target snapshot

- [x] All 495 imports occur directly in the umbrella. The complete
  build passed with warnings as errors, using the target lockfile
  and `nightly-2026-11-05`. Fresh kernel replay passed, as did
  `make check CHECK_TARGETS=+Silmaril.SSA.Krishnaswami.Thms`
  with Lake using a separate build directory. The
  [transitive audit](../../../../tests/ssa/krishnaswami/Audit.lean)
  found only the three permitted axioms across 1,375 local modules
  and 39,276 constant entries (28,856 theorem entries).
- [x] Checked all 217 entries in [declarations.tsv](declarations.tsv)
  against their source modules, public target import chains and a
  fresh client of the umbrella. Their universe parameters matched.
  The printed type expressions for 211 matched after erasing
  binder names and metadata. Six contained the source Mathlib’s
  `Finset.instUnion`. Translating those applications of
  `Union.union` to `Max.max` with `Finset.instMax` gave matching
  types. Checked the translated types and definitional equality
  with the target kernel. Finset union equals supremum by
  reflexivity on both toolchains.
- [x] Checked the three syntax files against the source. Imports
  and visibility changed, and the proof of `SSA.Tm.up_pure` moved
  behind its public theorem. `SSA.Rgn.ren_id`, originally in both
  `Ord.RegRen` and `Ord.Strict`, is shared in the port.

All 1,375 local modules of this aggregate, the toolchain, Lake
configuration and dependency manifest are unchanged at `85f8ee1`.
Batch S below includes the umbrella.

This audit compares **selected types**. For the wider comparison of
declarations and definition bodies, see the [port](https://github.com/hiloopai/silmaril-lean/pull/12193).
The [independent comparisons](integration.md) and claims in the
notes outside the formal statements need their own checks.

## Additional results

[Selected declarations](extensions.tsv) identify a public import and
kernel kind for each additional result. `adapted` credits Krishnaswami’s
later Lean proofs. `new` identifies a Silmaril declaration, including
new proofs of Krishnaswami’s statements and counterexamples to proposed
extensions. Rule numbers by themselves refer to the concurrent notes.
`ideas`, `powerset`, `par` and `fork` refer to the corresponding
`lab-assertions-*.md` notes. `heap` refers to `heap-monad.md`.
`decision 45` refers to the [later choice proposal](corrections.md#fork-preconditions-and-choice).
`base`, `sigma`, `EEC` and `ssa` refer respectively to the base
assertion calculus, `lab-sigma.md`, `lambda-iter-and-eec.md` and
`ssa.md`. Other entries identify [comparisons](integration.md)
or describe the result. The last column gives a replay revision
for each row. Earlier dates are retained when rechecking a name.

At [`85f8ee1ee8dac14d677514b908480aaeb21eeccb`](https://github.com/hiloopai/silmaril-lean/commit/85f8ee1ee8dac14d677514b908480aaeb21eeccb),
clients resolved **883 additional names** through **327 public imports**.
These include 845 theorems, 37 definitions and one inductive type.
Together with the 217 names selected from the pin this gives **1,100
distinct names** through **450** imports, tested one header at a time.
Batches N–T include all those headers and the pinned umbrella.
The union covers **5,741 Silmaril modules**. All seven passed
warning-as-error builds, fresh kernel replay and transitive axiom
audits. Scoped `make check` passed for 245 build targets, as did
the [read](#testing-both-sides-of-stoup-substitution) and
[pool](#using-the-pool-bridge) clients. These are checks of
selected library APIs. The executable regressions are outside
this scope.

The later checks keep that snapshot fixed. Fresh replay, strict builds,
scoped `make check` and the axiom audit passed on the separate roots
below. Across batches N–X the transitive audit found only `propext`,
`Classical.choice` and `Quot.sound`. The counts below include
generated declarations. The number of entries is no measure of
the number of claims settled.

- [`f305511e4870f721cdef301df85d2f4093376bba`](https://github.com/hiloopai/silmaril-lean/commit/f305511e4870f721cdef301df85d2f4093376bba)
  adds 84 names. Batches U–W cover 1,808 Silmaril modules. They
  include 132 more modules and all four that changed from N–T.
  U ran at [`0125b75`](https://github.com/hiloopai/silmaril-lean/commit/0125b75df83b26d4fba5a4e915daa157583b0f02),
  V at [`b01d253`](https://github.com/hiloopai/silmaril-lean/commit/b01d253259d0abadbd18debbb93366519be63e69)
  and W at `f305511`. The import closures and build inputs
  for U and V matched those at `f305511` byte for byte.
  All 1,184 names resolved through 476 individual imports.
  The [two-sided lifting client](#testing-two-sided-lifting) passed.
- [`75f1bf101953f45ca48c0a5700bc0108986a0070`](https://github.com/hiloopai/silmaril-lean/commit/75f1bf101953f45ca48c0a5700bc0108986a0070)
  adds ten names. Batch X includes 30 more modules and all
  five that changed. Nine earlier names have changed dependencies.
  The client below resolved all **1,194 names** through
  **481 individual imports** at this revision.
  Of the 977 outside the pin, 934 are theorems, 41 definitions
  and two inductive types.

At each later revision the module sources, Lake project, toolchain
and manifest matched the respective build inputs. Earlier replays
apply where the dependencies are unchanged. The union
is **5,903 Silmaril modules** across these three snapshots.

At [`d490c2024973cc59f4a0d483b8f3f92fe7385cf0`](https://github.com/hiloopai/silmaril-lean/commit/d490c2024973cc59f4a0d483b8f3f92fe7385cf0)
the client resolved **1,374 distinct names through 571 imports**.
Batches Y1–Y9 add 180 names (173 theorems, seven definitions).
Six come from Krishnaswami’s [later RA topics](../../ssa-krishnaswami-dec16.md).
The other 174 are Silmaril additions. See the
[exchange example](#testing-exchange) for both interpretations of M8.

- Fresh kernel replay, strict builds and the transitive axiom
  audit passed for all nine batches. Only `propext`,
  `Classical.choice` and `Quot.sound` occurred.
  `make check` passed with the 40 listed roots as `CHECK_TARGETS`.
- The nine batches load 4,150 distinct Silmaril modules. The
  union with N–X is **6,517**. The dependency sources, toolchain
  and Lake files for each new replay matched this revision
  byte for byte. Both previously checked files that changed
  are included, as are all imports of the 19 earlier names
  with changed dependencies. The pinned umbrella is unchanged.
- The nine standalone Lean clients in the comparison guides
  at this revision passed with warnings as errors. Building
  `+Silmaril.Proofs.SSA.SSAOrdinary.Axioms` separately checked
  687 declarations. This last file runs an audit. The ordinary
  proofs are replayed in Y6.

At [`654d69e`](https://github.com/hiloopai/silmaril-lean/commit/654d69ec2182eaddc8021c1593cd33d2847fe366)
the client checked **1,644 names through 691 imports**. Batches
Z1–Z13 add 269 theorems and one definition. Of these, 56
are adaptations of Krishnaswami’s later proofs. The
[16 December changes](corrections.md#source-changes-of-16-december-2026)
explain how to resolve paths and names for the two newer versions.

- Strict builds, fresh kernel replay and the transitive axiom
  audit passed for each batch. Only `propext`, `Classical.choice`
  and `Quot.sound` occurred. Scoped `make check` passed with
  the 35 roots. The local sources in each replay, toolchain
  and Lake configuration matched this commit byte for byte.
- Z1–Z13 cover 4,214 distinct Silmaril modules, including
  all ten changed modules from the earlier replays and the
  imports of all 18 affected selections. The union with
  N–Y9 contains 7,576 modules. The pinned umbrella and
  its dependency sources are unchanged.
- Every one of the 576 and 583 distinct topic headers in
  the respective version maps belongs to the corresponding
  umbrella’s imports. The [December audit](../../../../tests/ssa/krishnaswami/Dec16.lean)
  checked 56,971 constants across four versioned trees.
  The [second audit](../../../../tests/ssa/krishnaswami/B387.lean)
  checked 57,445 across five. Each also covers eight
  retained topics absent from the corresponding source.
  These checks concern the public port. The linked port
  guides report the comparisons to the original types.
- All 16 self-contained Lean blocks with imports in the
  comparison guides passed with warnings as errors.
  The [mixed Sail audit](../../../../tests/ssa/sail-mixed-scheduler/Audit.lean)
  and [client](../../../../tests/ssa/sail-mixed-scheduler/Client.lean)
  passed. Building `+Silmaril.Proofs.SSA.SSAClosure.Axioms`
  separately checked 943 declarations.

**Amendment of 16 December.** At [`07f231d`](https://github.com/hiloopai/silmaril-lean/commit/07f231d054939f326e6fb13b756ca89370a31833)
the same client checked **1,676 names through 700 imports**.
Batch Z14 adds 32 new Silmaril theorems concerning
[bracketed locks](../../../../Silmaril/SSA/RALockTranslation/README.md),
[two total typings](../ssa-total-exits.md),
[expression separation](../ssa-expression-reflection.md) and
[threaded derivations](comparisons/contexts.md#laws).
Strict builds, scoped `make check`, fresh replay and the same
axiom audit passed for its four roots. This batch includes
the five changed dependencies and every import of the 11
affected selections. The union with N–Z13 is **7,629**
modules. All 16 comparison clients passed again, as did
the standalone examples for the first three additions above.

**Clients and comparisons of 16 December.** At [`fbf1808`](https://github.com/hiloopai/silmaril-lean/commit/fbf18084172a6ad8a9012aed3a30f98d1f733cc9)
**1,791 names resolved through 751 individual imports**. The last
115 selections are new Silmaril theorems. Batches Z15–Z22 cover all
281 new or changed SSA, MLIRSSA and Sail modules since `07f231d`,
including proofs. The 14 changed dependencies affect 40 earlier
selections. Their headers are all in these batches. The combined
coverage of N–Z22 is **7,896 distinct Silmaril modules**.

- All eight batches passed strict builds, fresh kernel replay
  and the transitive axiom audit. Only `propext`,
  `Classical.choice` and `Quot.sound` occurred. For batches
  Z15, Z17 and Z19 the replay preceded this revision. Every
  dependency blob and the Lake and toolchain pins match it.
- Scoped `make check` passed for the 24 replay roots and six
  additional headers or clients from the typed translation,
  contracts, resource, mutex and futex APIs. The
  [infinite scheduler client](../../../../tests/ssa/sail-infinite-scheduler/Client.lean)
  also passed. The three [guide clients](clients.md#run-the-clients)
  passed independently and together through a fourth importing
  module. Fresh replay and axiom checks covered all 25 of their
  declarations. They are outside the index counts.
- All 22 standalone Lean blocks importing Silmaril in the
  comparison guides passed with warnings as errors. So did
  12 further blocks from topic guides changed since `07f231d`.
  The [later results](README.md#results-published-after-the-replay)
  have a separate revision and narrower checks.

| Replay version | [Batch of imports](roots.tsv) | Lean roots | Silmaril modules | Constant entries | Theorem entries |
| --- | --- | ---: | ---: | ---: | ---: |
| `610948c` | A · Pools, revised judgments, RA, dialects and native comparisons | 40 | 2,352 | 89,079 | 55,785 |
| `610948c` | B · Purity, powerset heap and spawn | 6 | 379 | 11,736 | 8,189 |
| `45584be` | C · Revised umbrella, concurrent syntax and safety, SSA, assertion completeness, raw RA and CAS contracts | 17 | 1,958 | 51,925 | 37,231 |
| `45584be` | D · Determinism, resumptions, substitution and contexts, metalanguage, whole cells and separation logic | 13 | 1,118 | 29,036 | 19,537 |
| `ff56aab` | E · Ordered pools, context representation, powerset equations, spawn translation, contracts and lock outcomes | 12 | 1,244 | 35,401 | 24,868 |
| `ff56aab` | F · Sequential equations, multiple spawns, Sail ranges and SQLite mutex | 4 | 970 | 39,715 | 24,886 |
| `26f95f6` | G · Fork motion, protected allocation and Sail bulk calls | 6 | 760 | 33,626 | 19,999 |
| `26f95f6` | H · SQLite LLVM views and typed machine entries | 4 | 615 | 55,116 | 29,055 |
| `dc94879` | I · Strong monads, powerset completeness, pthreads and weak-memory bulk loops | 15 | 819 | 32,712 | 20,038 |
| `524346a` | J · Inner uniformity, residuals, fixed-specification flowcharts and ghost operations | 6 | 926 | 26,518 | 19,149 |
| `524346a` | K · Spawning loops, pure transitions, historical assertions, native equations and RA moving frames | 6 | 1,517 | 39,227 | 24,325 |
| `0ade77f` | L · Typed thread laws, effects, fair scheduling, pool traces, substitution, ghost actions and RA histories | 11 | 1,243 | 32,293 | 23,388 |
| `0ade77f` | M · Local heaps, framed outcomes, program transformations, heap models, higher-order values and cyclic regions | 12 | 1,801 | 51,878 | 32,135 |
| `85f8ee1` | N · Concurrent judgments, RA histories, scheduler and pool observations | 20 | 1,764 | 40,103 | 28,764 |
| `85f8ee1` | O · Base assertions, historical models, implementation maps and restrictive exits | 11 | 1,055 | 31,626 | 22,136 |
| `85f8ee1` | P · Heap algebras, EEC†, effects, institutions and SSA presentations | 14 | 1,701 | 61,754 | 39,438 |
| `85f8ee1` | Q · Compiled, indexed and native equations | 5 | 2,100 | 67,553 | 41,597 |
| `85f8ee1` | R · Indexed LambdaSSA | 1 | 1,011 | 41,319 | 21,497 |
| `85f8ee1` | S · Pinned aggregate and other SSA headers | 39 | 2,594 | 81,605 | 53,259 |
| `85f8ee1` | T · Native calculi, machine and memory models | 15 | 1,867 | 101,944 | 58,622 |
| `f305511` | U · Base stoup substitution, powers and copowers, restrictive exits | 3 | 1,127 | 32,979 | 22,533 |
| `f305511` | V · C2, closed contexts, local label uniformity and structural EEC† | 5 | 1,329 | 30,440 | 21,070 |
| `f305511` | W · Atomic implementations, heap accessibility, primitive exchange and thread counterexamples | 4 | 1,113 | 26,524 | 18,726 |
| `75f1bf1` | X · Nested control for C3 and finite presentability of the heap categories | 3 | 510 | 13,314 | 9,097 |
| `d490c20` | Y1 · Allocation, S8, two-thread paths, contexts and implementations | 8 | 1,333 | 36,062 | 26,110 |
| `d490c20` | Y2 · Strict and ANF trees, isolated MLIR | 2 | 470 | 23,290 | 14,882 |
| `d490c20` | Y3 · Flat tables and selected typing derivations | 3 | 1,344 | 48,774 | 26,256 |
| `d490c20` | Y4 · Lower parallel tiers | 1 | 1,014 | 41,544 | 21,969 |
| `d490c20` | Y5 · Sequential foundations, translations, lexical rules and typed C2 | 4 | 1,613 | 45,906 | 29,853 |
| `d490c20` | Y6 · Ordinary SSA, Kleisli image, nesting, parallel regression and H2 | 6 | 2,071 | 77,331 | 46,301 |
| `d490c20` | Y7 · Executions, segments and pool feedback | 2 | 660 | 15,196 | 10,783 |
| `d490c20` | Y8 · MLIR graph classes, arity checks, lexical reduction and nonrefinement | 4 | 1,594 | 60,092 | 34,470 |
| `d490c20` | Y9 · Base weakening, reset laws, pool observations and RA | 10 | 1,138 | 30,474 | 21,267 |
| `654d69e` | Z1 · Native and extrinsic MLIR regions | 2 | 496 | 23,926 | 13,880 |
| `654d69e` | Z2 · Flat paths, divergence and invocation histories | 1 | 582 | 18,414 | 10,135 |
| `654d69e` | Z3 · Base and threaded rules, sequential lifting and existing-cell completeness | 4 | 1,057 | 31,103 | 22,734 |
| `654d69e` | Z4 · Moving frames, shared histories, stores and stationary cuts | 5 | 861 | 21,688 | 15,528 |
| `654d69e` | Z5 · Powerset completeness tests | 1 | 378 | 10,203 | 6,736 |
| `654d69e` | Z6 · Lexical region reflection and allocation chains | 2 | 745 | 24,383 | 17,223 |
| `654d69e` | Z7 · December calculus, weakening, loop counterexamples and finite branching | 5 | 2,520 | 63,418 | 45,004 |
| `654d69e` | Z8 · Ghost witnesses and blocking | 1 | 391 | 8,945 | 6,062 |
| `654d69e` | Z9 · Mixed Sail turns, exact stores and arbitrary exit refinements | 3 | 1,345 | 50,020 | 33,079 |
| `654d69e` | Z10 · Extensionality and typing | 1 | 911 | 27,588 | 19,653 |
| `654d69e` | Z11 · Ordered MLIR effects and closure conversion | 4 | 515 | 26,105 | 15,381 |
| `654d69e` | Z12 · Contextual β and vector refill | 3 | 1,078 | 33,018 | 23,383 |
| `654d69e` | Z13 · Later RA frames and all thread laws, M9 and allocation exchange | 3 | 2,654 | 66,410 | 47,877 |
| `07f231d` | Z14 · Total S8, lock translation, expressions and threaded receiver rules | 4 | 1,235 | 31,411 | 22,677 |
| `fbf1808` | Z15 · Typicality, exact heap inputs, grades and local divergence | 6 | 1,175 | 33,809 | 24,652 |
| `fbf1808` | Z16 · Initialized stores, bracketed locks, whole owners and havoc rules | 4 | 1,376 | 29,113 | 20,875 |
| `fbf1808` | Z17 · Standalone expression reflection and ordered MLIR feedback | 2 | 535 | 24,927 | 14,698 |
| `fbf1808` | Z18 · Stoup expansion, M9 reset and measured threaded uniformity | 5 | 1,051 | 30,797 | 22,396 |
| `fbf1808` | Z19 · Free and havoc, finite non-atomic histories | 2 | 1,143 | 26,958 | 19,278 |
| `fbf1808` | Z20 · Limits of direct simulation and public open-pool reports | 2 | 1,019 | 29,304 | 21,432 |
| `fbf1808` | Z21 · Infinite Sail schedules and program race freedom | 1 | 1,049 | 39,661 | 25,702 |
| `fbf1808` | Z22 · Affected dialect and race comparisons | 2 | 229 | 17,066 | 9,190 |

The first 194 results were checked at
`610948c2072b4b8e7109baf38331112c738bc41f`, including a replay at
`b99de2d8a811badc06341b3d41d8047ae1c082ee`. The next 113 were
checked at `45584be641aa49ab4aad5b7355e93a3a74fa8671`, including
a replay at `db41427714f28ccb77a03f6f437131224660cdb3`. A further
76 were checked at `ff56aabd502f52c007be037250d79a91b207d661`,
including a replay at
`04b153a944d842220f1edf3869586273d6bcd4e8`. Within each pair
the earlier batch’s modules, toolchain and manifest were unchanged
at the later revision. Scoped `make check` passed for these sets.
The next 28 belong to `26f95f6c51878de1c73cc21412a0af9310ee38e0`
and 34 to `dc94879baa0a97a87789a483cbee55c0d7862d97`.
Batch H’s modules and lockfile were identical at both revisions.
Batches J and K add 49 names at
`524346addd956edf458ef8bf21fa9626776e5c2a`. Batches L and M
add 120 at `0ade77f823c483c30c2014e41e98a2142d9a6606`.
Batches N–T add 269 at `85f8ee1` and repeat the checks on the
previously selected imports. The [example below](#using-the-pool-bridge)
and scoped `make check` passed with 154 public imports at
`524346a` and 196 at `0ade77f`.

The batches overlap and include proof modules and worked examples.
For native indexed LambdaSSA the earlier replay used `SCF.Validation`
and `Institution.Exact`. Batch R uses `IndexedLambdaSSA.Checks`
after the [instance correction](https://github.com/hiloopai/silmaril-lean/pull/12443).
The comparisons of instruction sites and
mapped ELF files in the [SQLite inventory](integration.md#sqlite-shared-library)
have independent checks in the linked guides.
The checklists link later pull requests to identify where to find
results outside these replay batches.

To reproduce an earlier result, keep a copy of this ledger **outside**
the checkout. The archived library commits predate the updated indices.
In a clean checkout at one of the linked commits, set `LEDGER`
to the absolute path of that copy and `SNAPSHOT` to the first seven
characters of the commit. In a current checkout the defaults test
the cumulative index through `fbf1808`. For the
[separate follow-up](#follow-up-imports-and-replay)
set `SNAPSHOT=0951e17`. The client builds the selected headers
and inspects each name through its listed import alone. Set
`JOBS` to run that many clients in parallel.

```sh
set -eu
ledger=${LEDGER:-docs/projects/compilers/ssa-v2}
snapshot=${SNAPSHOT:-fbf1808}
lake env python3 - "$ledger" "$snapshot" <<'PY'
import csv
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

ledger, snapshot = Path(sys.argv[1]), sys.argv[2]
counts = {"85f8ee1": 1100, "f305511": 1184, "75f1bf1": 1194, "d490c20": 1374, "654d69e": 1644, "07f231d": 1676, "fbf1808": 1791}
earlier = {"610948c", "45584be", "ff56aab", "26f95f6", "dc94879",
           "524346a", "0ade77f"}
if snapshot == "0951e17":
    tables, versions, count = ("extensions.tsv",), {snapshot}, 62
else:
    tables = ("declarations.tsv", "extensions.tsv")
    versions = earlier | set(list(counts)[:list(counts).index(snapshot) + 1])
    count = counts[snapshot]
groups = defaultdict(list)
seen = set()
for table in tables:
    with (ledger / table).open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if table == "declarations.tsv":
                header = "Silmaril.SSA.Krishnaswami." + row["topic"] + ".Thms"
            elif row["replay_at"] in versions:
                header = row["import"]
            else:
                continue
            name = row["declaration"]
            assert name not in seen, name
            seen.add(name)
            groups[header].append(name)

assert len(seen) == count
subprocess.run(["lake", "--wfail", "build"] + ["+" + h for h in groups], check=True)

def check(header):
    names = groups[header]
    code = ["module", f"import {header}"]
    code.extend(f"#check @{name}" for name in names)
    if snapshot == "0951e17":
        code.extend(f"#print axioms {name}" for name in names)
    return subprocess.check_output(["lean", "-DwarningAsError=true", "--stdin"],
                                   input="\n".join(code), text=True)

with ThreadPoolExecutor(max_workers=int(os.getenv("JOBS", "1"))) as pool:
    for signatures in pool.map(check, groups):
        print(signatures, end="")
PY
```

For replay, use the revision in [roots.tsv](roots.tsv) for the
chosen batch. With the same `LEDGER` setting, the following
checks batch N. Repeat per batch and use the
[transitive audit](#checking-a-silmaril-checkout) on those roots.
The audit checks the proofs. Checking that a model meets an
individual theorem's premises is a separate step.

```sh
set -eu
batch=${BATCH:-N}
ledger=${LEDGER:-docs/projects/compilers/ssa-v2}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
awk -v b="$batch" '$1 == b {print $3}' "$ledger/roots.tsv" > "$tmp/roots"
test -s "$tmp/roots"
lake --wfail build $(sed 's/^/+/' "$tmp/roots")
sed 's/^/import /' "$tmp/roots" | lake env lean --stdin -o "$tmp/SSACheckBatch.olean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh SSACheckBatch' sh "$tmp"
```

### Follow-up imports and replay

At [`0951e17`](https://github.com/hiloopai/silmaril-lean/commit/0951e1770744817bb0a09d73e06d593abca6b0ac), 16 December 2026,
**62 theorems passed singly imported checks through 19 public
headers**. The [guide](README.md#results-published-after-the-replay)
gives the scope of these results. Filter [extensions.tsv](extensions.tsv)
on `replay_at = 0951e17` for the names. Set `SNAPSHOT=0951e17`
above to inspect the types and transitive axioms of just these
selections. At this revision the follow-up uses its own four
batches in [roots.tsv](roots.tsv).

| Batch | Subject | Roots | Silmaril modules | Constant entries | Theorem entries |
| --- | --- | ---: | ---: | ---: | ---: |
| Z23 | Flat padding, MLIR traces, CPS paths and same-base consequence | 4 | 1,054 | 37,781 | 22,765 |
| Z24 | S7, C2, C3, refill and individual havoc laws | 6 | 1,470 | 42,579 | 31,327 |
| Z25 | RA locks and orders, publication and context holes | 6 | 1,283 | 27,228 | 19,816 |
| Z26 | S2, autonomous pool divergence and DKL read traces | 3 | 887 | 25,579 | 17,738 |

Strict builds, fresh replay and transitive axiom checks passed
for these roots. They cover **3,119 distinct Silmaril modules**.
Only the three permitted axioms occurred. The 21 standalone Lean
examples in the corresponding guides also passed with warnings
as errors. Z23–Z25 ran before `0951e17`. All source blobs in
their import closures and all build pins match that revision.
These four batches overlap the older ones. The 1,791 earlier
client checks remain tied to `fbf1808`.

### Later individual imports

At [`a5729ba`](https://github.com/hiloopai/silmaril-lean/commit/a5729ba7b7bf7594369861f6b41c05b30d21d247), 16 December 2026,
strict builds, **37 individually checked theorem names** and
13 guide examples passed. Each row gives one complete import.
For each suffix append it to the namespace with a dot, then
use `#check @` and `#print axioms` on the resulting name.
Only the three permitted axioms occurred. The checks used
three successive builds. Earlier inputs were unchanged by
the later additions. This comparison has no fresh replay
and contributes no rows to the replay indices.

| Import | Namespace | Suffixes |
| --- | --- | --- |
| `Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Thms` | `Silmaril.Machine.MemInterface.V2.Sail.FutexDRF` | `checked_iff`, `no_fault`, `replay` |
| `Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Thms` | `Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler` | `workers_iff`, `workers_out`, `reflect_stream`, `no_faults`, `diverges_iff`, `stale_mutex`, `naked_fault` |
| `Silmaril.SSA.BasePreservation.Parameters.Thms` | `SSA.BasePreservation.Parameters.Checked` | `sound`, `weaken`, `substitute` |
| `Silmaril.SSA.ContextsComparison.Reindex.Thms` | `SSA.ContextsComparison.Reindex` | `ctxEq_iff`, `represents_iff`, `exact_cells`, `distinguishes`, `tail_represents` |
| `Silmaril.SSA.FiniteConsequence.Thms` | `Silmaril.SSA.FiniteConsequence.Freeze` | `separation`, `monadic_satisfiable`, `monadic_not_valid`, `program_separation` |
| `Silmaril.SSA.HavocDerivations.Thms` | `SSA.HavocDerivations` | `read_commute`, `read_past`, `free_past` |
| `Silmaril.SSA.RALockTranslation.Block.Thms` | `SSA.RALockTranslation` | `block_iff`, `block_exact`, `block_retired` |
| `Silmaril.SSA.RAPrograms.Initialization.Thms` | `SSA.RAF.Program` | `region_agrees`, `program_agrees`, `outR_observations`, `Initialization.exposure_distinguishes` |
| `Silmaril.SSA.RestrictiveExits.Cycles.Thms` | `Silmaril.SSA.RestrictiveExits.Cycles` | `equation_iff_empty`, `not_regionS8`, `not_loopS8`, `padded_no_total`, `cancel_lock_iff` |

At [`bb9e1c6`](https://github.com/hiloopai/silmaril-lean/commit/bb9e1c693751c924790f89768d8a12bc13b8d6c5) the same strict build, import and axiom checks
passed for **17 additional names** and five guide examples.
These imports are also outside the fresh replay totals.

| Import | Namespace | Suffixes |
| --- | --- | --- |
| `Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Thms` | `Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection` | `refines`, `publication` |
| `Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Thms` | `Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership` | `program_drf`, `typed_region`, `typed_label` |
| `Silmaril.SSA.MorphismCompleteness.CellTypicality` | `Silmaril.SSA.MorphismCompleteness.CellRules` | `reserved_lawful`, `tag_separation`, `not_typical` |
| `Silmaril.SSA.RALockTranslation.Flow.Thms` | `SSA.RALockTranslation` | `plan_thread`, `plan_parallel`, `plan_map` |
| `Silmaril.SSA.ResetSeparation.Thms` | `SSA.ResetSeparation` | `counterexample`, `respects`, `schema_valid`, `premise`, `conclusion_valid`, `not_derivable` |

### Comparisons after the replay

The intermediate comparison following batch Y9 used
[`a4489a66ac174443ec8fbebb048054921de668e5`](https://github.com/hiloopai/silmaril-lean/commit/a4489a66ac174443ec8fbebb048054921de668e5)
(16 December 2026). Z1–Z13 include these topics in a subsequent
fresh replay. At the intermediate cutoff, strict builds passed for the following
changes, as did the standalone Lean examples in the comparison
guides. The client below checked the transitive axiom sets of eight
selected declarations. All used only the three permitted axioms.
These checks do not constitute a fresh replay of the later revision.

| Change | Scope |
| --- | --- |
| [#12506](https://github.com/hiloopai/silmaril-lean/pull/12506) | Original C2 rules on reads, writes and frees at arbitrary heap sizes. Exact failure criterion for typed C2. |
| [#12521](https://github.com/hiloopai/silmaril-lean/pull/12521) | A label first mentioning a reserved name cannot output that name under the target support test. |
| [#12522](https://github.com/hiloopai/silmaril-lean/pull/12522) | Isolated MLIR to native and indexed extrinsic LetIter and λSSA. |
| [#12523](https://github.com/hiloopai/silmaril-lean/pull/12523) | Read forwarding and guarded dead stores in the pinned threaded rules. |
| [#12524](https://github.com/hiloopai/silmaril-lean/pull/12524) | Krishnaswami’s later RA scheduler, revised safety, total laws and pool adequacy. |

```sh
set -eu
lake --wfail build \
  +Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Thms \
  +Silmaril.SSA.ContextsComparison.Stores.Thms \
  +Silmaril.SSA.LocalDivergence.Thms \
  +Silmaril.SSA.TypedCompleteness.Existing.Thms \
  +Silmaril.SSA.KrishnaswamiDec16.RA.ConsTotLaws.Thms \
  +Silmaril.SSA.KrishnaswamiDec16.RA.PoolAdequacy.Thms \
  +Silmaril.SSA.KrishnaswamiDec16.RA.ViewMono.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Thms
import Silmaril.SSA.ContextsComparison.Stores.Thms
import Silmaril.SSA.LocalDivergence.Thms
import Silmaril.SSA.TypedCompleteness.Existing.Thms
import Silmaril.SSA.KrishnaswamiDec16.RA.ConsTotLaws.Thms
import Silmaril.SSA.KrishnaswamiDec16.RA.PoolAdequacy.Thms
import Silmaril.SSA.KrishnaswamiDec16.RA.ViewMono.Thms

#print axioms SSA.Indexed.MLIR.Regions.Relational.Form.toNative
#print axioms SSA.ContextsComparison.Stores.dead_store
#print axioms SSA.LocalDivergence.loop_disclosure
#print axioms SSA.TypedCompleteness.Existing.equation_iff
#print axioms SSA.TypedCompleteness.Existing.failure_iff
#print axioms SSA.RAV.Over.rSafeDTot_iff
#print axioms SSA.RAV.Over.ctxEq_iff
#print axioms SSA.RAV.not_rSafeD_view_mono_write
LEAN
```

### When a raw read preserves the entire store

At the revision of Z9, the two moving-frame tests below agree
for a read versus a constant return. Both are equivalent to
[the same payload and view condition](comparisons/ra.md#the-six-heap-equations-at-exact-stores).
The [failure of composition](assertions.md#parallel) for unrestricted
environments concerns more general programs.

```sh
set -eu
lake --wfail build +Silmaril.SSA.SeparationComparison.HeapLaws.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.SSA.SeparationComparison.HeapLaws.Thms

open SSA SSA.RA SSA.SeparationComparison.HeapLaws
open Silmaril.SSA.RARawTriples

example {τ x : ℕ} {h : WStore ℕ (Val ℕ)} {u : View ℕ}
    {hist : Hist ℕ (Val ℕ)} (v : Val ℕ) (names : Finset ℕ)
    (key : h.val.val τ = some (.view u))
    (cell : h.val.val x = some (.hist hist)) :
    (raW ℕ (Val ℕ)).AgreeNom names (lower τ (read x)) (Tree.ret v) h ↔
      (raW ℕ (Val ℕ)).AgreeAlong (lower τ (read x)) (Tree.ret v) h :=
  (read_nom_iff key cell names v).trans (read_along_iff key cell v).symm

#print axioms SSA.SeparationComparison.HeapLaws.six_fail
LEAN
```

**Separate check at [`0393f01`](https://github.com/hiloopai/silmaril-lean/commit/0393f01bc8c7959fbbd5785dd75f4e6bcd6ccff8).**
A strict build of `+Silmaril.SSA.SeparationComparison.Reachable.Thms`
and the [initialized client](https://github.com/hiloopai/silmaril-lean/blob/0393f01bc8c7959fbbd5785dd75f4e6bcd6ccff8/docs/projects/compilers/ssa-v2/comparisons/ra.md#from-one-view-and-an-empty-heap) passed.
In `SSA.SeparationComparison.Reachable` the transitive
axioms of `program_reaches`, `six_reachable`, `program_values`,
`program_safe`, `program_not_refAt`, `backed_reaches`,
`reachable_read` and `peer_iff` stayed in the permitted set.
This was a targeted import and axiom check outside Z1–Z14.
Batch Z16 includes these proofs.

Positive view coordinates refer to histories in the initialized
whole. For a globally current reader, `reachable_read` gives
the read equation. If only locally current, `peer_iff` tests
the other histories. The separating program uses a fixed raw
action schedule and retains the effect of acquiring information
from a discarded read. It makes no comparison of arbitrary
schedulers or lock protocols.

### Testing exchange

This [M8 example](comparisons/actions.md#m8-and-the-boundary-of-the-refutation)
uses the same endpoints, refinement and input in both propositions.
The first compares framed outcomes in one local model. The second
excludes every derivation using the specified common signature laws.
Both prefixes are typed nonblocking. Build at the revision of Y7.

```sh
set -eu
lake --wfail build +Silmaril.SSA.ExecutionComparison.Exchange.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.SSA.ExecutionComparison.Exchange.Thms

open SSA.Ref SSA.ExecutionComparison.Exchange

example : EqReg exits before after inputs ∧
    ¬ Der shared grades (.eqReg exits before after inputs) :=
  ⟨holds, underivable⟩

#print axioms SSA.ExecutionComparison.Exchange.holds
#print axioms SSA.ExecutionComparison.Exchange.underivable
LEAN
```

### Testing both sides of stoup substitution

In (S4) the failed substitution uses an imprecise observation.
The positive proof for two reads and the failure at both region
and label types use the **same** standard specifications, effects
and heap equations. Run this client from the repository root.

```sh
set -eu
lake --wfail build +Silmaril.SSA.StoupRead.Standard.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.SSA.StoupRead.Standard.Thms

open SSA SSA.Ref Silmaril.SSA.StoupRead

example : RegionFailure (Std.ax ℕ) ∧ LabelFailure (Std.ax ℕ) :=
  Standard.failures ℕ

#check @Silmaril.SSA.StoupRead.Standard.twice
#print axioms Silmaril.SSA.StoupRead.Standard.failures
LEAN
```

### Testing two-sided lifting

For (S8) in the threaded calculus, changing just the exit
assertion changes derivability even though the trees coincide.
This client of the [counterexample](../ssa-restrictive-exits.md#counterexample-to-two-sided-lifting)
uses the later snapshot in batch U.

```sh
set -eu
lake --wfail build +Silmaril.SSA.RestrictiveExits.Counterexample
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.SSA.RestrictiveExits.Counterexample

open SSA SSA.Ref Silmaril.SSA.RestrictiveExits.Witness
open scoped ProdAlg

example (T : ThrModel model) :
    (direct.emb T).den () = (bound.emb T).den () := same_tree T ()

example (b : Bool) :
    CDer specs (effects outer) (noAx outer)
      (.eqReg b (wide outer) (direct.emb outer) (bound.emb outer) (input outer)) ∧
    ¬ CDer specs (effects outer) (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  ⟨wide_eq outer b, separate b _⟩

#check @Silmaril.SSA.RestrictiveExits.Witness.both_on
#print axioms Silmaril.SSA.RestrictiveExits.Witness.not_lifting
LEAN
```

### Using the pool bridge

For the public result use `SSA.Std.CEq.out_ctx_std_inner` from
[`ContextHoles.Thms`](../../ssa-context-holes.md).
This smaller client combines Krishnaswami’s pinned standard context theorem
and pool adequacy with the new unbounded (P7). In particular the
conclusion of `SSA.Std.CEq.out_ctx_std_inner_of_depth` holds
without either truncation hypothesis. The flag `false` on the
**equation** excludes the laws for threads and locks. The typing
rules of the **context** and the use of effect transfer are
unrestricted. No premise about pool equality preserving effects
is needed. The example introduces no public declaration.

```lean
module
import Silmaril.SSA.PoolBisim.Thms
import Silmaril.SSA.Krishnaswami.Std.EqTEqCtx.Thms

namespace SSA
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Std
open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx sig} {l' : sig.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

example {R R' : CRule → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w := by
  have e := CEq.teqAt_ctx_std_inner h hC
  have pe : PoolEqAt (C.plug r) (C.plug r') P := by
    intro x q hq D hx hqD
    have b := poolBridgeT (thr 𝔸) localAct equivariant noInvent Heap.w1 (e.teq_univ hq hx hqD)
    exact ⟨b.1.shows, b.2.shows⟩
  exact pe.out_eq equivariant noInvent Heap.w1 e.valid_left e.valid_right γ hp hj

end Std
end SSA
```

## Checking a Silmaril checkout

From the repository root, this prints the present and missing public
imports in dependency order. Use a clean checkout so that file presence
reflects the revision being checked.

```sh
python3 - <<'PY'
import csv
from pathlib import Path
ledger = Path("docs/projects/compilers/ssa-v2")
with (ledger / "files.tsv").open() as f:
    topics = [r for r in csv.DictReader(f, delimiter="\t")
              if r["path"].startswith("lean/SSA/")]
assert len(topics) == 495
for r in sorted(topics, key=lambda r: (int(r["depth"]), r["path"])):
    topic = Path(r["path"]).relative_to("lean/SSA").with_suffix("")
    header = Path("Silmaril/SSA/Krishnaswami") / topic / "Thms.lean"
    name = ".".join(header.with_suffix("").parts)
    print("present" if header.is_file() else "missing", name, sep="\t")
PY
```

For a single topic, build and inspect the statements in a fresh client.
The following example checks the two indexed completeness results.

```sh
set -eu
root=Silmaril.SSA.Krishnaswami.Complete.Complete.Thms
lake --wfail build "+$root"
lake env leanchecker --fresh "$root"
lake env lean --stdin <<'LEAN'
module
import Silmaril.SSA.Krishnaswami.Complete.Complete.Thms
#check @SSA.Eqv.iff_interp
#check @SSA.LEqv.iff_interp
#print axioms SSA.Eqv.iff_interp
#print axioms SSA.LEqv.iff_interp
LEAN
```

For the transitive audit, feed the following to `lake env lean --stdin`
in the source `lean/` directory. For Silmaril replace the two source
imports with the public target headers under examination and replace
the `SSA` module prefix in the filter with `Silmaril`. This also
audits the imported proof modules. Check the set of modules against
the inventory so that a missing import cannot pass unnoticed.

```lean
import Lean
import SSA
import SSA.Std.MetaRewrite

open Lean
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`SSA).isPrefixOf m then
      let entries := env.header.moduleData[i]!.constants
      IO.println s!"{m}\t{entries.size}"
      for c in entries do
        for a in (← collectAxioms c.name) do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "{c.name} depends on {a}"
```

## Updating a result

1. Identify the note, section or local rule number and revision. Keep
   the pin’s file and section indices stable. Record a later correction
   with its own revision and the hypothesis or conclusion that changed.
2. Identify the defining topic, public import, declaration, all
   premises and the observations compared. Include inverse directions
   only when proved. If replacing a construction with an existing
   one, give the comparison map and a theorem about its interpretation.
3. Verify names **and types**. For a definition, compare its computation
   rules or body. Discharge law fields with proofs for an actual model.
   Include a legal input for a guarded rule and a separating example
   for a restriction. Give a countertheorem for a false claim.
4. Record build and replay roots, axiom audit, target commit and
   any outstanding cases next to the checked item. Rerun the
   [source checks and full regression suite](../../../../AGENTS.md)
   with `make check` for a library release.

The [Lake globs](../../../../lakefile.toml) cover `Silmaril.SSA.+`
and `Silmaril.Proofs.SSA.+`. Keep the reusable port in SSA, with
dependencies on Prelude, Semantics and Logic. Calculi and Machine may
each use SSA. Neither may import the other under the stated region
map. Process can use Machine but has no direct SSA dependency.
A [course](../../../../Silmaril/Courses/ConcurrentSSA/Sail/Thms.lean)
can illustrate the combined theories as a leaf. A library comparison
needing additional imports requires a deliberate dependency decision.
Keep paper views as leaves and proof imports out of executable closures.
