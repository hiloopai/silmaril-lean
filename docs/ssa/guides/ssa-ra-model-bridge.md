# Neel Krishnaswami's concurrent SSA under release/acquire

Neel Krishnaswami wrote *ssa-v2*, including the calculus, machines, examples
and supporting proofs. This extension uses revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and terms](../../../NOTICES/KrishnaswamiSSA/README.md).
The comparison below is a new Silmaril result for his concurrent calculus.

For a closed region with the standard concurrent separation logic derivation,
the release/acquire (RA) scheduler has exactly the standard scheduler's
observations. **Ownership supplies the visibility hypothesis.** Steps are
defined even for untyped programs, and a stale read is possible without
synchronization. The proof covers arbitrary scheduling and all admissible
message choices.

## Using the result

Import [`Silmaril.SSA.RAModelBridge.Thms`](../../../Silmaril/SSA/RAModelBridge/Thms.lean).
Names below are in `SSA.RAModelBridge`. See the
[execution rules and predicates](../../../Silmaril/SSA/RAModelBridge/Defs.lean).

1. Take `hr` of type `Ref.CDerOn (Std.specs A) E Ax CRule.NoEqEffect …`
   for a closed standard region `r`. Split the initial heap into a part
   `h` and a frame `g` with `hj : Join h g m.heap`. Require
   `hw : m.WF`, `hv : Sees m (.inl root) h` and the usual precondition
   `hp` on `((h, emp), Obs.obs ⊤ ∅)`. For `Memory.initial`, use
   `initial_wf` and `initial_visible`.
2. `typed_correct hr hw hj hv hp` gives `Correct` for
   `startAt root (r.den PUnit.unit) m`. Its fields are `.certified`,
   `.safe` (no reachable fault) and `.post` (framed exit postcondition up
   to bound-name renaming). `typed_total` uses the total judgment with
   the observation resource restored at exit. It also gives `.finite`,
   `.unblocked` and `.completion` from **every** finite prefix.
3. `valid_correct` and `valid_total` take semantic validity directly.
   For example, with the equality semantics, law and effect-preservation
   hypotheses of `Ref.CDer.valid_std`, use the first component of that
   theorem. No unconditional equality or RA effect law is assumed here.
4. For a pool returning any nominal `X`, `correct_of_triple hc hh hj ht`
   and `total_of_triple hc hh hj ht` accept a certificate, precondition
   membership, a heap split and the corresponding standard scheduler triple.
   The postcondition remains an arbitrary `Set (X × Heap A)`.
   `safeD_certified` constructs the initial certificate from the upstream
   thread safety judgment.

### What the comparison preserves

| Declaration | Guarantee |
| --- | --- |
| `step_certified`, `run_certified`, `certified_current` | Every reachable pool has a matching pool with parts. Each pending live access sees the latest message. |
| `move_project`, `run_project` | The standard machine can perform the same turn, reach the same pool and heap, and exit with the same bound names. |
| `move_realize`, `reaches_realize`, `exits_realize` | Realize standard behavior from well-formed memory. Fresh swaps in runs avoid the reserved names and the clock's support. Exit observations agree in `Res`. |
| `fault_iff`, `faults_realize`, `faults_iff` | Immediate faults agree under well-formedness. Every standard reachable fault is realizable. The converse uses currency of pending live accesses throughout the run, without assuming safety. |
| `exits_iff`, `diverges_iff`, `out_eq` | For a certified pool, exits modulo fresh names and divergence agree with `Mt.withSched` on `SSA.run c.pool`. A reachable fault overrides the outcome set. Deadlock is separate from divergence. |
| `part_sc`, `free_lock`, `points_to_lock` | A visible fragment has an upstream `RA.SC` representation. A free lock owns a fragment satisfying its formula and visible at its view. A points-to fragment realizes `RA.viewLock (RA.cellInv x)`. |

## Source and modeling choices

Locations below are relative to Krishnaswami's pinned source. The underlying
work and its cited references retain their original attribution.

- *λ_lab with assertions: threads on separate parts*,
  `notes/lab-assertions-par.md` §§9.1–9.4 and `lean/SSA/Model/RA*.lean`.
  The bridge uses the original `RA.Hist` and `RA.View`. Reads join the
  selected message's view. A write can use any unused timestamp above the
  writer's view. Only a new maximum changes the projected heap.
  `read_exact` and `write_exact` are biconditionals with `raMachine`.
  `raW_step_iff` relates actions on well-formed stores to the raw machine.
- *λ_lab with assertions: fork and join — a plan*,
  `notes/lab-assertions-fork.md` §§2, 5, 7 stage 7.
  `Move` adapts the control clauses in `lean/SSA/Thread/Pool.lean`.
  Fork copies the parent's view, join merges the stopped child's view,
  and detach performs no merge. Newlock and release publish to the lock.
  Acquire and destroy merge into the thread, which keeps its own identity.
  These are implicit scheduler effects.
- `Memory.pack` gives live histories and distinct, private view-cell
  addresses to the upstream store. `publish_fork` and `collect_join`
  witness its copy and merge actions. `alloc_pack` additionally requires
  freshness for the packed store and the value. `free_pack` is store
  deletion. The upstream RA signature has no free action. Internally a
  retired history remains available to justify timestamps in old messages.
  Fresh names remain reserved across steps. A heap-changing logical step
  resets histories and views to a common initial baseline.
- The new invariant extends the annotated pool relation. The simulation
  adapts `lean/SSA/Thread/PoolClosed4.lean` (`Rel.forward` and thread
  departure) and the fresh-name argument in `PoolClosed2.lean`
  (`Machine.PoolExits.chain`). The source of the typing and triple
  premises is `lean/SSA/Conc/{EffStd,Closed}.lean` and `Std/Specs.lean`.
  No source theorem is changed.

## Checks and examples

```sh
lake build --wfail +Silmaril.SSA.RAModelBridge.Thms
```

In a Lean file importing the header, use `#print axioms SSA.RAModelBridge.out_eq`
and similarly for each theorem of interest.

- `fork_join_value` adapts the value extraction in `Std/Example.lean`.
  The child writes 1, the parent joins, reads and frees. An exit exists and
  every exit returns 1, for any frame.
- `lock_total` runs `Std.prog2` from `Std/ExampleLock.lean`. Both
  threads use the same dynamic lock. The parent joins, destroys the lock
  and frees the cell. The postcondition is the source's `Std.post2`.
  This theorem does not assert reachability of both numeric results.
- `use_after_free_fault` exhibits a free step followed by a fault in
  both machines for an intrinsically sorted `Ref.CTm`.
- `stale_read` exhibits a write of 1 and an admissible read of 0 by
  another thread. The standard read cannot return 0.

## Boundaries

The transport applies to scheduled pools with a certificate. Arbitrary
heap-tree translations to raw `raW` and parallel triples for named
families in the older `raLocks` machine are separate problems in §9.4.
The standard data signature has no CAS. This scheduler uses abstract locks.
Its totality theorem concerns those locks and places no fairness assumption
on the scheduler. The bridge does not equate all racy RA programs with
sequential consistency or specify a hardware memory model.

## Memory-resident spin locks

The second model implements stage 8 of Neel Krishnaswami's
*λ_lab with assertions: fork and join — a plan*,
`notes/lab-assertions-fork.md` §§2, 4, 7, at the revision cited above.
The model and simulation are new. The control rules follow
`lean/SSA/Thread/Pool.lean`. The synchronization instructions use
`RA.casF` and `RA.writeF` from `lean/SSA/Model/RAMachine.lean`.

Import [`Silmaril.SSA.RAModelBridge.Spin.Thms`](../../../Silmaril/SSA/RAModelBridge/Spin/Thms.lean).
The following names are relative to `SSA.RAModelBridge.Spin`.

```sh
lake build --wfail +Silmaril.SSA.RAModelBridge.Spin.Thms
```

### The implementation

[The state and rules](../../../Silmaril/SSA/RAModelBridge/Spin/Defs.lean)
keep the upstream thread trees and modes. Each live lock has a private
Boolean history. `State.pool` computes the table used for comparison
and nominal freshness from the most recent bits. `encode` initializes
words for an abstract pool. `decode_encode` recovers the whole pool
configuration. No lock table is stored in `State`.

- Each word has a local address space. `none` is the synchronization
  location, and `some x` carries data timestamp `x`. In the two-cell
  representation, `some q` is the scratch view cell. `word_wf` proves
  well-formedness at the start of each instruction. `probe_machine` and
  `put_machine` give biconditionals with the raw machine's CAS and
  checked write on this store.
- An acquire node remains pending across failed probes. Each probe
  starts with the thread's data view and word timestamp zero. CAS
  compares false (free) and writes true (held). A success commits the
  merged data view to the thread. A failure updates only the scratch
  view, which is discarded. It may have read an older held message.
- Release checks the held bit and writes false with the releasing
  thread's view at any timestamp greater than the current word clock.
  Every superseded free message already has a successor written by a
  successful CAS. Thus a CAS cannot win on an old free message, even
  when releases leave gaps. See `free_latest`, `probe_true_iff`,
  `probe_false_iff` and `put_iff`.
- Word creation starts free and publishes the creator's view. Destruction
  requires a free word, collects its publication and removes it.
  The free payload resides in the memory's lock view, so a logical reset
  also resets that publication. The saved older payloads cannot win.

### Simulation and its limits

| Declaration | Guarantee |
| --- | --- |
| `advance_project`, `advance_realize`, `run_iff` | Advancing turns match abstract turns in both directions. Erasing retries preserves the exact decoded endpoint and bound names of a finite run. |
| `exits_iff`, `fault_iff`, `faults_iff` | Exits and reachable faults agree with the RA table, even for untyped pools. Missing words, invalid releases and invalid destruction fault. A failed comparison can retry. |
| `standard_exits`, `standard_faults` | Comparison with the original standard scheduler under the same certificate or visibility conditions as above. |
| `correct`, `completion` | Transfer safety and framed postconditions. With a total table triple, every finite prefix still has a possible exit. |
| `diverges_iff` | Unfair divergence is exactly table divergence **or** a reachable retry. |
| `progress_diverges`, `eventually_retries`, `no_fair_path` | Infinitely many advancing turns imply table divergence. If it is excluded, every infinite path eventually stays at one state taking only retries. A total table triple rules out infinite paths if continuously available advancing turns are eventually taken. |

`lock_program` applies the comparison to `Std.prog2`, including possible
completion after each prefix. `freed_cell_fault` reflects the invalid read
in the second model. In `poll_diverges`, the history is free, held, free.
The only thread can win immediately or repeatedly read the older held bit.
The table cannot diverge there. Scheduling that thread alone cannot force
the CAS to observe the new message.

This is a scheduler-level implementation with private words, a scratch
view on failure and checked, increasing release writes. The results do
not cover arbitrary aliased data and lock locations, persistent acquisition
of data views on failed probes, unchecked unlock instructions, ISA
lowering or unrestricted C11 executions. The explicit progress condition
in `no_fair_path` includes message selection. A derivation from distinct
hardware memory and scheduler fairness axioms, or a general stage 9
fairness theorem, is outside this result.
