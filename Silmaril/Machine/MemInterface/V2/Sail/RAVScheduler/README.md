# Sail byte programs at Neel Krishnaswami’s RAV scheduler

**Neel Krishnaswami** wrote *ssa-v2*, the concurrent λ_lab calculus and
both SSA schedulers. The [pinned port](../../../../../../NOTICES/KrishnaswamiSSA/README.md)
at `80df7eaef18731316a51ccf036a32b6eb662b033` supplies
`lean/SSA/Thread/{State,Run}.lean`. The [later port](../../../../../../docs/projects/ssa-krishnaswami-dec16.md)
at `418a92e2115fbe42c3517ba368f32d789c8cb00f` supplies
`lean/SSA/RA/{Act,Cur,Sched}.lean` and the model in
`notes/concurrent/ra/model.md` R4–R5. Both ports are unchanged.
The translation, syntax check, comparison and counterexamples here are new Silmaril work.

For **existing threads sharing one installed mutex**, successful typed
Sail executions and steps of the later scheduler agree on issuers,
replies and erased bytes. The reverse direction can start with *any*
concrete RAV run once the program passes the syntax check below.
No result requires fairness.

## A program on both schedulers

`InfiniteScheduler.worker` is a recursive λ_lab region based on
Krishnaswami’s `Std.child2`. Slots 0 and 3 repeatedly acquire mutex 2,
write 1 to byte 1 and release. The free mutex alone starts current.
`workers_iff` applies to every schedule. `workers_out` constructs the
alternating run and proves divergence belongs to the nonfaulting RAV
outcome set. The [public clients](../../../../../../tests/ssa/sail-rav-scheduler/Client.lean)
also reflect an arbitrary concrete prefix and check both failures below.

```lean
import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Thms

open Silmaril.Machine.MemInterface.V2.Sail
open RAVScheduler InfiniteScheduler

example (b : RaceLadder.Model) :
    SSA.RAV.RPoolDiverges (SSA.RAV.mach Nat) ravWorkers.control ravWorkers.mem ↔
      ∃ q k, q 0 = start ∧ RawRuns b 0 q k (SchedulerRA.single 1 1) :=
  diverges_iff points_closed workers_ready workers_aligned points_live points_productive b
```

## Proof index

| Question | Hypotheses and results |
| --- | --- |
| Is it the same program? | [Trees](Trees.lean) unfolds `translate` at reads, writes, thread nodes and returns, including recursive continuations. `translate_perm` and `translate_supported` preserve renaming and finite support. `Matches` checks every tree, child mode and lock entry. The main ID is reserved and distinct from children. |
| Where must the history be current? | [Aligned](Turns.lean) checks exact initial byte agreement and `SSA.RAV.Cur` for the **whole** RAV memory at the free lock or its holder. For each cell both the last publication view and last timestamp must be covered. [lift_turn](Step.lean) uses the pinned syntax invariant to identify the holder. Acquire takes the supremum, a write advances the view, and release copies it. Peers can remain stale. |
| Which executions lift? | [finite_iff, stream_iff, raw_stream_iff](Runs.lean) use `Invariant`, initial alignment and `Allowed` ticks on the initial mapped domain. The finite theorem fixes a raw control path. Infinite witnesses extend the preceding configuration at each cut. `turn_step` produces a genuine `RPoolStep` with an empty binder. `erase_turn` needs only successful turns and byte agreement. |
| Can RAV choose a different actor or time? | [Closed, Ready](Fragment.lean) check pinned program points, live slots, owner-only release, mapped 64-bit addresses, byte stores and every byte reply. [reflect_step](Reflect.lean) handles arbitrary unlabelled steps and reconstructs typed requests. [reflect_reach, reflect_stream, no_faults](Programs.lean) retain the given RAV endpoints or full stream and exclude reachable scheduler faults. `path_checked` gives all three Sail bases and both monitors. `InfiniteScheduler.program_drf` uses `Ready.guarded` even on tentative offers. |
| When can the program stop? | [enabled_iff, done_iff, exits_iff](Outcomes.lean) compare existence of a real step, returned values and all concrete exits. A held lock can block an acquire. No enabled turn alone does not imply return. `allowed_or_finish` isolates Sail’s acknowledgement of an ended slot. `program_iff` excludes ended points to remove the tick restriction. `diverges_iff` additionally excludes bottom, which RAV counts as divergence without a step. |

## Two limits proved by execution

- [stale_mutex](Workers.lean) leaves the race-free workers, thread views
  and memory unchanged. With a zero view on the free mutex, the main
  thread acquires it and faults on its write. Race freedom on Sail
  alone cannot establish initial RAV currency.
- [naked_sail, naked_store, naked_stale, naked_fault](Unguarded.lean)
  start both threads and the mutex current. The writer and reader
  bypass the mutex. Raw Sail RA admits the store followed by a read
  of the new byte. Its conflict monitor reports a race. Every RAV
  store time leaves the child stale, precluding that successful word
  and making `outR` fault. The two fault conventions are distinct.

## Observations and scope

[InfiniteScheduler](../InfiniteScheduler/README.md) already compares
Sail SC, synchronized RA and buffered TSO with the pinned scheduler.
Finite TSO endpoints are drained. Infinite TSO cuts use the owner’s
pending writes. The proof here composes through those SC observations.
[write_replaces](Outcomes.lean) shows that a RAV write removes **every**
previous message of its cell. Sail’s `history_persists` and
`workers_stamps` retain old messages. No common concrete clock, flush
order or publication table is required.

[RA-F](../../../../../../docs/projects/compilers/ssa-v2/comparisons/ra-f.md)
supplies `RAF.CompactStep` on the actual machine.
[RA-O](../../../../../SSA/RAVPool/README.md) compares a separate open
pool with a named environment through public observations.
Its `raw_publication_distinguishes` shows why one cannot infer
literal lock-view equality. Neither result identifies the typed Sail
control graph with the designated scheduler. This topic checks that
connection directly.

Names stay fixed. Fork, join, lock creation/destruction, allocation,
free, ghost commands and fresh-name policies are outside the turn
comparison. Unsupported base nodes translate to bottom and are
rejected by `Closed`. The whole-program arguments apply to the
installed fragment. They do not establish a compiler for all CSL
derivations, hardware behaviour or progress of individual threads.

## Reproduce

```sh
root=Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Thms
make check CHECK_TARGETS=+$root
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/sail-rav-scheduler/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/sail-rav-scheduler/Audit.lean
lake env leanchecker --fresh $root
```
