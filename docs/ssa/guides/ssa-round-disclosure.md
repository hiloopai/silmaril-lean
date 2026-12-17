# Reading a forgotten name before a round returns

**The literal exclusion in (E2) is false on the standard SC heap.** A
round can make an old payload readable without receiving it. This can
happen before any result, even when the mapped source and the target
are identical at every entry.

**Neel Krishnaswami** proposed (E2) in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, third reading, revision
`6c4d10a5469c7167da77163bcb62081540d55578`, lines 3846–3861 and
3877–3879. This is a claim in the text. The SC semantics, uniformity
premises and token law are his. See the [source notice][notice].
The counterexample, theorems about chains and Lean clients below are
original Silmaril work.

## Which statement fails?

Import [`Silmaril.SSA.RoundDisclosure.Thms`][api]. The namespace is
`SSA.Pool.RoundDisclosure`. [`Square`][defs] collects the premises
of [unrestricted uniformity on runs][unif]. The [uniformity client][uc]
checks the formulation in both directions against `EqSemRuns.Unif`
at the standard pool, without assuming that rule holds.

(P) allows the body comparison at every supported entry and every
admissible named observer, reservation, table, id and token. The
observer may know the forgotten name from the start. The finite
[`covers` clause][order] matches an observer state. It imposes no
identity of private schedules.

[`not_beforeResult`][theorems] refutes `BeforeResult Nat`, a consequence
of (E2) limited to a single private prefix followed by outside acquisitions
and joins. There is no initial outside access, no prior public move, no
private receipt of the name and no result. **There is initial supply.**
The name is a heap value already stored in a stopped thread's entry.

## A held lock hides a handle

The [program and script][gate] reserve 0 through 5. The source state
is `Val.name 4` and the map erases it to unit. Both bodies release
lock 3, reacquire it and return their state on the feedback branch.
The invariant requires the holding to be restored at that branch.
`Gate.square` proves run validity with the stated posts and both
directions of the full pool order, uniformly in the state and holding.
`Gate.projected` computes the mapped tree.

| Moment | Selected thread 0 | Outside observer |
| --- | --- | --- |
| Start | Held half of lock 3 and handle 1 | Unheld half of 3. No handle. No first take is possible. |
| Cut after release | Waiting to acquire 3, with an empty outbox | Can acquire 3 and receive handle 1. |
| Next outside move | Still waiting | Joins stopped thread 1 and receives address 2 containing name 4. |

The lock formula requires the handle. The handle formula allows any
value at address 2. Neither formula mentions 4. The selected thread
deposits only the handle. [`Gate.first`, `Gate.no_receipt` and
`Gate.two_moves`][theorems] give the actual schedule, including both
moves of the same named observer. No continuation or step of the
selected pool intervenes. In the competing schedule `Gate.can_return`
the thread reacquires first and reaches the backedge. The outside
schedule needs no assumption about what happens after the join.

**Why another start cannot force receipt here.** For any supported cache
value `v`, `Gate.covers_iff` proves that the *same* observer reaches its
last cursor exactly when `v = .name 4`. `Gate.table_edit` replaces 4 by
5 without changing an address or token. Both programs now fail the
observer's test. Unlike the [fixed-table comparison][receipt], the
body equation survives this and every other admissible test.

## What follows from the order?

- [`Square.observations`][api] applies the [name-flow results][flow] to
  the round. An actual public receipt requires an initial payload or a
  strictly earlier outside deposit containing the name. A possible read
  at a finite cut requires such supply by the cut. This accounts for
  caches even when they were inaccessible at the start.
- [`Takes`][chain] retains the last slot and payload of a nonempty
  acquire/join chain. [`access_iff`][bounds] recovers `Access`.
  `Takes.tokens` bounds the payload's token support by that of the
  acting part at the cut, using a good table and
  [Krishnaswami's `TokNamed`][tok]. This includes formula names. Heap
  values have no such bound.
- `Takes.transport` allows edits even to intermediate payloads. Their
  tokens and heap addresses stay fixed. The terminal payload is
  preserved exactly if its slot is exempt.
- [`receipt_or_edit`][bounds] applies `LeR` at a second supported start
  with an admissible table patch, the same frame layout, no stored
  supply and [replayable earlier outside moves][receipt]. Either an
  actor in the **original** private schedule received the name or
  **every** accessible occurrence is in an editable terminal slot and
  can be removed while preserving its layout. One exempt occurrence
  suffices to force a receipt. The actor can differ from the publisher.

**Scope.** (N) concerns what the pool gives. Here the outside takes a
payload the selected pool never gave. The example does not model an
earlier loop round creating a fresh secret or show that a round deposited
the secret. For pool-written parts and results, the [disclosure criterion
at a cut](ssa-offer-ni.md) infers an actual external input or identifies
a name already in the observer's token. The construction of compatible
loop scripts and unrestricted Unif remain open. The chain
theorems concern finite sequences of acquisitions and joins. The
second-start argument does not guarantee a suitable edit for every cut.

## Reproduce

The [cut client][cut] checks both table values and proves that every
admissible clearing of this cache must edit the terminal slot. The
[receipt client][positive] locates a real receipt for an exempt output.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.RoundDisclosure.Thms'
lake build --wfail +Silmaril.SSA.RoundNames.CachedName.Thms \
  +Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Defs \
  +Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms
for f in tests/ssa/RoundDisclosure/*.lean; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f" || exit 1
done
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RoundDisclosure
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Silmaril.SSA.RoundDisclosure.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/RoundDisclosure/Thms.lean
[defs]: ../../../Silmaril/SSA/RoundDisclosure/Defs.lean
[unif]: ../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Conc/EqUnifRuns/Defs.lean
[order]: ../../../Silmaril/SSA/Krishnaswami/Thread/PoolEnv/Defs.lean
[gate]: ../../../Silmaril/SSA/RoundDisclosure/Gate/Defs.lean
[theorems]: ../../../Silmaril/SSA/RoundDisclosure/Gate/Thms.lean
[chain]: ../../../Silmaril/SSA/RoundDisclosure/Chain/Defs.lean
[bounds]: ../../../Silmaril/SSA/RoundDisclosure/Chain/Thms.lean
[tok]: ../../../Silmaril/SSA/KrishnaswamiTokNamed/Std/TokNamed/Thms.lean
[receipt]: ssa-round-receipt.md
[flow]: ssa-round-names.md
[uc]: ../../../tests/ssa/RoundDisclosure/Uniformity.lean
[cut]: ../../../tests/ssa/RoundDisclosure/Cut.lean
[positive]: ../../../tests/ssa/RoundDisclosure/Receipt.lean
