# Byte lifetimes inside Neel Krishnaswami’s concurrent SSA scheduler

**Neel Krishnaswami** wrote *ssa-v2*, including the standard heap, scheduler,
concurrent separation logic (CSL) and fork/join example. The
[public notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md)
identifies revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The Sail interpretation, comparison proofs and two-worker program here are
new Silmaril work. The pinned port is unchanged.

Start with a CSL-certified pool and represent its heap as numeric bytes.
For any finite word of admissible offers from this pool, **sequential
consistency (SC), synchronized release/acquire (RA) and drained FIFO TSO
agree** on replies and the final allocator heap. Allocation and free can occur between other turns.
Exclusive byte permissions follow from the source pool relation. The race check
and RA history cover the entire word, including both lifetime boundaries.

## A typed run

[Workers.program](Workers/Defs.lean) adds a worker before Krishnaswami’s
[`Std.prog1`](../../../../../SSA/Krishnaswami/Std/Example/Thms.lean) from `lean/SSA/Std/Example.lean`.
[Workers.derived](Workers/Thms.lean) proves the CSL judgment in both modes
using the original `prog1_der` under weakening.

| Turns | Effect |
| --- | --- |
| 1–5 | Parent spawns worker `i`. While the parent waits, `i` allocates a byte at `a` initialized to 2, frees it and finishes. Parent joins `i`. |
| 6–10 | Parent allocates 0 at `b`, gives the byte to worker `j` at fork, and waits. Worker writes 1 and finishes. Join transfers the byte back. |
| 11–13 | Parent reads 1, frees the cell and finishes. The pinned scheduler returns 1. |

`Workers.runs` constructs the word, both weak-memory runs, the checked Sail
calls and a pinned exit for **any** compatible frame and distinct `a, b`.
Every source heap entry, Sail byte and preexisting live block survives.
The generation counter advances twice. `Workers.drf` covers all feasible
prefixes, including offers other than the ones used in this existence proof.
[Tests](Tests.lean) put a live byte valued 42 at 9, use 8 and 10, start the
counter at 7, and rule out using 8 twice.

[Handoff.runs](Handoff/Thms.lean) gives the original single-cell example by
itself. `join_permission` shows that **every** permission path gives the
child’s byte to the parent at join. The parent already knows the location.
The source join returns unit. `inside_word` appends this handoff after a
feasible RA prefix which reaches the program’s entry tree. It checks protocol
readiness and freshness at that cut, permits other live threads, and preserves
the prefix’s events and intermediate frame. The constructed RA run may
choose different timestamps for the prefix.

## Proof index

Names below are in `Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership`.

| Source or question | Public evidence |
| --- | --- |
| `lean/SSA/Std/Model.lean`, `HeapAlongSteps.lean` | [Issue and Calls](Defs.lean) use the actual erased heap nodes and [Sail allocator](../Alloc/README.md). [calls_iff, calls_word](Comparison.lean) match successful calls in both directions with SC backing accesses and the exact decoded heap. |
| `notes/concurrent/proofs-safety.md` K2, `lean/SSA/Thread/PoolClosed4.lean` | [RangeOwnership](../RangeOwnership/README.md) supplies `At` from a CSL certificate and byte agreement. [ra_prefix, offered_permissions](Comparison.lean) construct a transfer path for the entire word. `MixedScheduler.overlap_hb` then orders overlapping accesses. |
| First race and UB | [program_drf, accepts_iff](Thms.lean) exclude reachable first races on all three bases and equate the RA and checked-call observations of [RaceUB](../RaceUB.md). The final offer may guess an infeasible reply. Both the writes-only and full conflict policies are covered. |
| Weak memory | [ra_iff_sc, ra_iff_calls](Comparison.lean) use one synchronized RA execution. [tso_iff_calls, tso_prefix, fifo_projects](Buffered.lean) handle empty-buffer endpoints, pending stores and projection to the [mixed scheduler](../MixedScheduler/README.md). |
| `notes/concurrent/model.md` §5.5 | [source, ra_source](Thms.lean) build a [Path](Trace.lean) with byte agreement at every cut, actual pinned pool steps and [RA bridge](../../../../../../docs/ssa/guides/ssa-ra-model-bridge.md) steps. Finish acknowledgements stutter. `exits` projects a done pool. `post` recovers a certified framed postcondition up to nominal renaming. |
| Lifetimes and names | `fresh_binders` proves uniqueness and reserve growth. `path_binders` identifies the original scheduler binder. `table_safe` preserves validity and all dead generations. `Handoff.retired` and `Alloc.dead_check` reject the spent ticket. |

## Why the representation works

- `SchedulerRA.agrees` maps each present byte to its unsigned numeric
  `SSA.Val` and absence to absence. Each accessed cell has a one-byte,
  offset-zero ticket with full authority. Allocation checks the next generation
  and room for a positive, disjoint layout ending at or below `2^64`.
  Source freshness also excludes names in the pool and reserve. Neither an
  unoccupied numeric address nor a generation number alone suffices.
- Initialized source allocation is one private `malloc64 1` plus an immediate
  checked store. Free clears the allocator byte. In the continuous backing
  history free writes a hidden zero, and `Ledger.heap` masks retired addresses
  as absent. Both lifetime actions count as ordinary writes for race detection.
- [The permission proof](../../../../../Proofs/Machine/MemInterface/V2/Sail/LifetimeOwnership/Route.lean)
  tracks every earlier footprint in the growing reserve. At a fresh allocation
  it can assign that unused coordinate to the issuer throughout the prefix.
  The initial assignment on virgin bytes can therefore depend on the word.
  An existing byte can change owners only along a synchronization edge.
  The proof gets the next permission before validating the reply.
- RA starts with empty prior history beyond the initial message. Source replay
  needs a certified pool, matching control and bytes, and `FreshClock` outside
  the reserve. `fresh_start` and `clock_step` establish this bound from an
  initial heap. The two machines need no equality of timestamps.
- [Buffered](FIFO.lean) requires **all** buffers empty on entry to allocation
  or free and commits the backing byte immediately. Ordinary turns use the
  existing FIFO rules. Synchronization drains the issuer and any publishing
  thread. At undrained cuts, replay uses each owner’s pending stores.

The comparison concerns successful offers. It excludes malloc failure,
interleaved initialization, pointer-valued bytes, reallocation, atomics,
private lock creation/destruction and infinite executions. `Handoff.reuse` proves
that an independent allocator call can reuse the address, read back an
arbitrary new byte and reject the old ticket. This bridge retains
nominal names and old messages, so it forbids reuse within a word. No
completeness claim covers arbitrary source schedules or allocator choices.

## Public client

```lean
module
import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Thms

open Silmaril.Machine.MemInterface.V2.Sail LifetimeOwnership

example {g : SSA.Heap Nat} {h : Alloc.Heap} {a b : Nat}
    (ha : Handoff.Compatible g h a) (hb : Handoff.Compatible g h b) (hne : a ≠ b) :
    ∃ B, B.card = 4 ∧
      (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run (Workers.initial g).pool) g B (.num 1) g := by
  obtain ⟨i, j, _, _, B, _, offers, _, _, _, path, _, _, ex⟩ := Workers.runs ha hb hne
  have nd : [i, a, b, j].Nodup := (fresh_binders offers).1
  have names : B = [i, a, b, j].toFinset := path_binders path
  exact ⟨B, by rw [names, List.toFinset_card_of_nodup nd]; rfl, ex⟩

#print axioms LifetimeOwnership.ra_iff_calls
#print axioms LifetimeOwnership.program_drf
#print axioms Workers.runs
```

Run from the repository root.

```sh
lake --wfail build +Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Tests
make check CHECK_TARGETS=+Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Tests
find Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership \
     Silmaril/Proofs/Machine/MemInterface/V2/Sail/LifetimeOwnership -name '*.lean' |
  sed 's,\.lean$,,;s,/,.,g' | lake env xargs -n1 sh -c \
  'SILMARIL_REPLAY_MODULE="$1" lean -DwarningAsError=true tools/compiler-explorer/Replay.lean' _
```
