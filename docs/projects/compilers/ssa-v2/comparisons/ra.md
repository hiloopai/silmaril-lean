# Release/acquire, ownership and refinement

**[Neel Krishnaswami](../../../../../NOTICES/KrishnaswamiSSA/README.md)**, *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions-par.md` §§9, 11.3–5 and
`notes/lab-assertions-fork.md` §7 stages 7–8.
The [original definitions and proofs][port] use namespace `SSA`.
Linked extensions are Silmaril work. **New** below denotes
[`SSA.SeparationComparison`][api]. See [Parallel](parallel.md) for the
four moving-frame observations and [the checklist](../assertions.md#ra).

## What a memory action guarantees

Claim | Evidence and qualification
---|---
§§9.1–2. Histories and views | [RAState, RAStep][port] represent a finite map of whole histories and view cells. Views are zero off finite support. Timestamps are natural numbers. `Store.join_iff` uses disjoint keys, `Store.w1` distributes support. Names can occur in values and views in addition to keys. This also matters for pointers in the ordinary heap.
§9.1. [Atomic transitions][machine] | `readF` chooses any message at or beyond the reader's timestamp and joins its published view. `writeF` inserts at **any vacant** later timestamp and publishes the updated view. `casF` acquires on mismatch. A match can succeed only at a vacant immediate successor. `allocF` creates a zero message carrying the allocator's view. `forkF` copies a view. `joinF` takes the pointwise maximum and consumes the second view.
§§9.2–3. Enabledness, locality, names | The six `RA.*_ne_none_iff` lemmas require the indicated cells and distinct join operands. Read and CAS need a readable message. `ra_not_blocked` gives at least one result whenever enabled. `Out.up/down`, `newStep_local`, `ra_localAct`, `ra_equivariant`, `ra_noInvent` justify framing and `ra_par` / `ra_par_ghost`. Allocation and fork avoid **support**, including the allocated payload's names. `raSched` supplies choice.
§9.3. **New** effects and exchange | [`read_effects`][ra] lifts the two-message step example to failures of both tree predicates, even for equal payloads. `fork_det`, `join_det` give framed determinism on owned view cells, modulo the fresh fork result. [`ra_exchange`, `ra_commute_havoc`, `ra_havoc_past`][fp] prove the separate-action and havoc laws with name bounds on raw stores. Only join may release room. Single havoc exchange excludes it. This supplies semantic laws, without declaring a new signature of syntactic axioms.
§§9.3–4(a,b). **Repair** for well-formed union and freshening | `ra_wf_step`, `WF.reaches`, `WF.down`, `wfInv` check that each stored view hits a message at every history present. [Par.Sub][sub] restricts steps without loss when the invariant is preserved. `raW` retains equivariance, locality, progress, I8 and W1. **New** [`wf_join_iff`][ra] checks cross references in **both** directions. `raw_w2` holds. `not_wstore_w2` refutes W2 on the whole subtype: moving one view away from a history starting at one exposes a missing zero. `initialized_w2` suffices when both parts have zero messages. [`zero_reaches`][fp] preserves initialization.
§9.4(c). Current views | `Current` is per view. `write_other_not_current` refutes simultaneous preservation. [RAModel][model] `SC` requires only the one view key and exactly the heap's histories, each last value visible. `raW_triple_read/write/cas/alloc` give the usual value and update specifications, with presence for accesses. `raW_triple_sync` joins two represented parts. `raW_triple_unsync` forks a disjoint partition. The view key is outside the represented domain.
§§9.4(c), 11.3. Carrying heap triples | [RARawTriples][raw] `heap_triple_exact` preserves exact posts without free. `history_reaches` and `free_not_exact` obstruct exact deletion. `heap_triple` writes zero at retired keys and needs a supported tree. `heap_par` and `heap_par_exact` also require supported posts. Fresh allocation need not reuse retired addresses.

## The six heap equations at exact stores

**New**, §§9.3 (I4), 9.6. [`HeapLaws.six_fail`][laws] compares
`raW.out` after [`RARawTriples.lower`][raw]. **One** well-formed store
representing a current single-cell heap refutes all six equations.
The location and view key must differ. The heap payload is arbitrary.

Equation | Why the comparison fails and when it can hold
---|---
Read a known value | `read_changes_current` uses one message at time zero. Its view mentions a third key outside the represented heap. The reader returns the right value but acquires information at that key. See the initialized execution below for a reachable whole containing such a part.
Store the current value | `write_same` finds a strictly advancing write from any owned view and history. The write cannot refine return.
Overwrite or write before free | `write_write`, `write_free` reuse `eliminate_not_exact` on current histories. The shorter program can advance by one, which two writes cannot match.
Write to a new cell or immediately free it | `alloc_write`, `alloc_free` need only the view key. The longer program has an extra message at a positive time. Restriction of the fresh name preserves the distinction. The two rules mentioning free use retirement by a zero write. The raw signature has no deletion action.

**Exact repair for read.** Given both cells, `read_iff`, `read_nom_iff`
and `read_along_iff` characterize equality with returning the value
in fixed, named and unrestricted moving frames. **Every** readable
message must have that payload and a published view pointwise below
the reader's. `read_current_iff` reduces this to domination of the last
message's view. `read_initial` gives a positive instance for any initialized
heap cell outside the view keys. Eliminating an *unused* read by one-way
refinement has a weaker, existential test below.

### From one view and an empty heap

**New** [`SeparationComparison.Reachable`][reach] resolves the role of
initialization. `backed_initial` and `backed_reaches` prove that every
positive coordinate of every private or published view refers to a history
in the whole, including after CAS, allocation, fork and join.

- **Globally current reader.** `reachable_read` proves the read equation
  in every fixed and moving frame of any part owning the two keys. The
  value is that of the last message. A reachable whole with a globally
  current reader cannot refute all six.
- **Locally current reader.** By `peer_iff` the exact read test reduces
  to the coordinates with histories in the complement. There the reader
  must dominate the view published with the last message.
- **Execution.** Allocate y with 0, copy the zero view to a peer, write
  1 at y through the peer and allocate x through that same view.
  `program_reaches` reaches the same store in both variants.
  `six_reachable` separates all six equations on the current single-cell
  part for x **and** on the reachable whole, where the reader is stale at y.

After this prefix, `program_values` proves that reading x and discarding
its payload forces the subsequent read of y to return 1. Skipping x
permits **both** 0 and 1. `program_safe` rules out reachable faults and
possible divergence in both cases. `program_not_refAt` separates the
programs even with all three fresh names bound. This is a fixed sequence
of raw RA actions with two view keys. The raw fork copies a view. The
result does not quantify over arbitrary schedules of the thread pool.

## Three lock interfaces

Interface | Proof and scope
---|---
§9.4(d), [RALock][lock] | A fixed-domain invariant gives a determinate `viewLock`. `raLock_triple_withLock` takes the part, joins into the lock view, runs the body, forks and exhales the restored lock part. Require a supported body and post, a supported result relation, a body triple for every invariant heap and a disjoint output partition. The thread leaves with a **new view key**. `raLock_write_read` returns the written value for a guarded cell absent from the private heap. `raLock_safe_par` gives stepwise safety for two threads with local triples, admissible actions, bounded supports and an injective registry.
§§9.4(d,e), 11.4. Named triples | [`raLocks_par`, `cells_par_start`][raw] impose determined replies and common finite support of registry and sensitive action arguments. `dynamicRelease_not_par` refutes registry support alone. The local invariant describes heaps through `SC`. The family cannot express arbitrary message protocols.
Fork plan, stage 7. [RA scheduler][bridge] | `publish_fork`, `collect_join` copy/merge views. Detach skips collection. Lock creation/release publish and acquire/destruction merge. Threads keep their identity. Free removes the live cell, retaining retired histories. A heap-changing ghost transition resets views and histories. `run_certified`, `certified_current`, `out_eq` compare the actual standard pool with the RA table, including possible divergence. `faults_iff` uses well-formedness and currency at reachable accesses. `use_after_free_fault` witnesses a reachable fault. `stale_read` separates unsynchronized execution.
Stage 8. [Private CAS words][spin] | `probe_machine`, `put_machine` justify a Boolean history, a scratch view discarded on failed probes and checked releases with increasing timestamps. `run_iff`, `exits_iff`, `faults_iff` compare decoded finite behavior to the table even without typing. `diverges_iff` adds reachable retry to table divergence. `poll_diverges` refutes termination by thread scheduling alone. See [fairness](../concurrent.md#fairness).

`RAModelBridge.typed_correct` uses a closed standard derivation without
`eq-effect`, a well-formed memory, a visible owned part, a split and the
precondition. `typed_total` additionally restores obligations and yields
completion from every prefix. [OuterSoundness.RA](../../ssa-outer-soundness-ra.md)
handles the standard effect rules. **New** [`lock_values`, `spin_values`][values]
transport both [MemoryDialects schedules][schedules] of `Std.prog2`.
It allocates a cell and a lock, forks, joins, destroys the lock and frees
the cell. On natural-number names both 0 and 1 are possible with an empty
live final heap. `lock_returns`, `spin_returns` exclude all other values
even in a frame. These results give no equivalence of arbitrary named
families with aliased lock and data words.

## Sharing an unlocked history

For §§9.4(e), 11.5 the new [`SeparationComparison.History`][history]
uses `raW` directly. Each private part owns a view. The whole history
at x is shared. `Messages x P` requires each message to carry an
allowed payload and a view stamped at that message's timestamp at x.

- `read_safe`, `write_safe` and `cas_safe` restore the invariant in
  **one atomic step**, with all view coordinates nondecreasing. Writes
  and successful CAS advance strictly at x. Failed CAS witnesses a
  permitted mismatch. The external frame remains intact.
- `thread_safe`, `threads_safe` allow arbitrary supported trees whose
  actions are accesses to x through the designated views, or scheduler
  choices. All potential writes publish allowed values. `threads_triple`
  gives framed partial correctness when the set of allowed values has
  finite support. Both threads may write. No currency assumption is needed.
- With distinct view keys and location, `initial` splits into two zero
  views and a shared history. `pair_bound` excludes reachable faults
  and all replies except the old and new numbers in any compatible frame.
  `after_write` witnesses both reads **from the same state after the
  write**. `pair_values` gives the exact scheduled returns.

This settles a one-location protocol. It gives no latest-value guarantee,
termination, or general rule for invariants coupling several histories.

## What the orders compare

Claim | Evidence and qualification
---|---
§9.5(c). Specification second | [Par.Refine][ref] `RefAt` puts a reachable specification fault at top. Otherwise the implementation must be safe and include no extra nominal exits or possible divergence. `Refines` tests every frame. Mutual refinement gives agreement. `Refines.triple`, `.not_diverges`, `.safe` transfer correctness. The safety rule needs persistent actions and empty sharing. **New** [`shared_overwrite`][both] refutes transfer with a shared invariant allowing 0 or 2: a transient write of 1 leaves all outcomes unchanged.
§9.5(c,d). Composition | `RefAt.bind_left` uses equivariance, I8 and supports. `bind_right'` uses reachable exits and no I8. [RARefine][raref] `raW_refines_bind` compares all continuations. `raW_par_mono` needs three safe trees with supports and D covering the original pair and whole. `raW_par_mono_along` needs only original and peer safety, D covering peer and whole. Both require a well-formed split. Fixed comparison uses peer locality, moving comparison its persistence. **New** `swap_inter` handles fault-top and `raW_inter_both` changes both slots given safe specifications and the same D for both pools.
§9.5(d,f,g). Changing frames | [RAMovingFrame][moving] `along_refines` recovers fixed refinement with supported trees and a safe implementation. `refines_dagger`, `nominal_bind`, `nominal_dagger` give conditional composition. `unrestricted_bind_counterexample`, `unrestricted_loop_counterexample` refute unrestricted composition. [Scheduler simulation](parallel.md#open-regions-and-limits) can lose divergence.
§§9.5(e), 9.6. **Repair** for optimization | [`tracks_step`, `logRefAt_bind_left/right`, `tracks_sc`, `logRefAt_pool`][moving] use forward views and history embeddings with coverage and CAS successor preservation. Require visible frames for moving replay and closed posts for triple transfer. `introduce_read` allows an unused read. `eliminate_read_iff` needs a readable message with dominated view. `allocation_counterexample` refutes unconditional downward preservation. `eliminate_write_iff` requires every legal slot to append under a payload support condition. See [the six equations](#the-six-heap-equations-at-exact-stores) for exact-store counterexamples.

**Comparison, §§9.5(a,b), 11.3.** [Dvir, Kammar and Lahav](../papers.md)
(ESOP 2024) use inclusion of closed traces with shared-memory interruptions,
downward views and disjoint time segments. Their finite language has fixed
locations. Here a peer changes a compatible frame, exits bind fresh names
and observe the store, and faults and infinite runs matter. The numeric
successor constraint and `Tracks` address some of the same atomic-update
and optimization questions. [**Maximality, §9.5(g)**](ra-order.md) holds
for supported separation contracts and separately safe composition.
Sharing a history can defeat replacement even in terminating executions.
**Open** are an adequacy or translation theorem
between those orders, general multi-location protocols and an
equation theory for dynamic lock families. [Other memory models](../integration.md#memory-and-races)
have separate race and fence hypotheses.

## Public client

Build with `lake build --wfail +Silmaril.SSA.SeparationComparison.Thms`.
Run `lake env lean -DwarningAsError=true Client.lean` on the following.

```lean
import Silmaril.SSA.SeparationComparison.Thms
open SSA SSA.SeparationComparison SSA.RAModelBridge
#check initialized_w2
#check raW_inter_both
#print axioms lock_values
example (root : ℕ) :
    ∃ B d, Spin.Exits root (Spin.encode
      (start root (SSA.Std.prog2.den PUnit.unit) Heap.empty)) B (.num 1) d ∧
      d.mem.heap = Heap.empty :=
  (spin_values root (.num 1)).2 (.inr rfl)
```

The shared-history example uses the separate public import
`lake build --wfail +Silmaril.SSA.SeparationComparison.History.Thms`.

```lean
import Silmaril.SSA.SeparationComparison.History.Thms
open SSA SSA.SeparationComparison.History
#check after_write
#print axioms threads_triple
example :
    ∃ w, (raW ℕ (Val ℕ)).Exits (pair 0 1 2 (.num 9)) (initial 0 1 2 7)
      ∅ ((), .num 7) w :=
  (pair_values (τ := 0) (ρ := 1) (x := 2) (by decide) (by decide) (by decide)
    7 9 (SepAlg.join_emp _) _).2 (.inl rfl)
```

Build `lake build --wfail +Silmaril.SSA.SeparationComparison.HeapLaws.Thms`
for the exact heap equations.

```lean
import Silmaril.SSA.SeparationComparison.HeapLaws.Thms
open SSA SSA.SeparationComparison.HeapLaws Silmaril.SSA.RARawTriples
#print axioms six_fail
example :
    ∃ h : RA.WStore ℕ (Val ℕ), RA.SC h.val 0 (Heap.single 1 (.num 7)).val ∧
      (raW ℕ (Val ℕ)).out (lower 0 (read 1)) h ≠
        (raW ℕ (Val ℕ)).out (Tree.ret (.num 7 : Val ℕ)) h := by
  obtain ⟨h, sc, no, _⟩ := six_fail (0 : ℕ) 1 (by decide) (.num 7)
  exact ⟨h, sc, no⟩
```

Build `lake build --wfail +Silmaril.SSA.SeparationComparison.Reachable.Thms`
for the initialized execution.

```lean
import Silmaril.SSA.SeparationComparison.Reachable.Thms
open SSA SSA.SeparationComparison.Reachable
#check peer_iff
#print axioms program_reaches
example (acq : Bool) :
    (∃ B w, (raW ℕ (Val ℕ)).Exits (program 0 (.num 7) acq)
      (start {0} Heap.empty) B (.num 0) w) ↔ acq = false := by
  rw [program_values]
  simp

example (τ : ℕ) : ∃ x y h g w,
    (raW ℕ (Val ℕ)).Reaches (program τ (.num 7) true)
      (start {τ} Heap.empty) (probe τ y true x) w ∧
    SepAlg.Join h g w ∧ RA.SC h.val τ (Heap.single x (.num 7)).val ∧ ¬ RA.Current w.val τ := by
  obtain ⟨y, ρ, x, w, tr, ty, ry, pub, run⟩ := program_reaches τ (.num 7)
  obtain ⟨stale, h, g, split, sc, _⟩ := six_reachable tr ty ry pub
  exact ⟨x, y, h, g, w, run true, split, sc, stale⟩
```

[reach]: ../../../../../Silmaril/SSA/SeparationComparison/Reachable/Thms.lean
[laws]: ../../../../../Silmaril/SSA/SeparationComparison/HeapLaws/Thms.lean
[history]: ../../../../../Silmaril/SSA/SeparationComparison/History/Thms.lean
[port]: ../../../../../Silmaril/SSA/Krishnaswami/Model
[api]: ../../../../../Silmaril/SSA/SeparationComparison/Thms.lean
[machine]: ../../../../../Silmaril/SSA/Krishnaswami/Model/RAMachine/Defs.lean
[ra]: ../../../../../Silmaril/SSA/SeparationComparison/RA/Thms.lean
[fp]: ../../../../../Silmaril/SSA/SeparationComparison/Footprint/Thms.lean
[sub]: ../../../../../Silmaril/SSA/Krishnaswami/Par/Sub/Thms.lean
[model]: ../../../../../Silmaril/SSA/Krishnaswami/Model/RAModel/Thms.lean
[lock]: ../../../../../Silmaril/SSA/Krishnaswami/Model/RALock/Thms.lean
[raw]: ../../../../../Silmaril/SSA/RARawTriples/README.md
[bridge]: ../../../ssa-ra-model-bridge.md
[spin]: ../../../ssa-ra-model-bridge.md#memory-resident-spin-locks
[values]: ../../../../../Silmaril/SSA/SeparationComparison/LockedProgram/Thms.lean
[schedules]: ../../../../../Silmaril/SSA/MemoryDialects/Typed/Examples/Thms.lean
[ref]: ../../../../../Silmaril/SSA/Krishnaswami/Par/Refine/Thms.lean
[both]: ../../../../../Silmaril/SSA/SeparationComparison/Refinement/Thms.lean
[raref]: ../../../../../Silmaril/SSA/Krishnaswami/Model/RARefine/Thms.lean
[moving]: ../../../../../Silmaril/SSA/RAMovingFrame/README.md
