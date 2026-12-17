# Can a successful same-value CAS add an erased outcome?

**No, when the CAS runs first in a singleton pool on initialized memory
and the direct continuation is safe.** The addressed cell must exist and
the caller must have seen its first timestamp. The continuation may
fork and run concurrently. **Beside an existing peer the rule can fail**
in the unrestricted physical machine. A reachable fault then masks
the whole outcome set.

[Neel Krishnaswami][notice] proposes a one-way comparison in *ssa-v2*
while discussing CAS failure. The [mismatch rule](cas-view-refinement.md)
orders the entire final histories. Here a successful CAS writes the
same value again. We compare the two **physical RA runs** under
Krishnaswami's last-value projection. The extra timestamp is real
and can affect later instructions.

## Use the rule

Import [`Silmaril.SSA.CASTimestampCollapse.Thms`][api]. In
`SSA.CASTimestampCollapse`, apply `discard_clocked fin hc e seen safe`
to compare `cas(l, w, w)` followed by `r` with `r` alone.

- `fin` gives finite **name support** for `r`. The run may be infinite.
- `hc` bounds clocks and rules out gaps. Obtain it from
  [`Clocked.empty` and `Clocked.reaches`][init] at a reachable start.
- `e` identifies the cell's history and `seen` bounds its first timestamp
  by the caller's clock. The caller need not be at the last timestamp.
- `safe` excludes reachable faults of the **direct** pool at this memory
  and view. A direct partial triple supplies it at any admitted framed start.

The [result][defs] `ErasedLe` covers every branch, even when both success
and mismatch are possible. Both programs are safe. Every prefixed exit
has a direct exit with the same private names and result, the same erased
heap and a smaller or equal final main view. Possible divergence and
possible deadlock transfer from prefixed to direct. `ErasedLe.observed_le`
gives `Pool.OutLe` on the same images of `outR` under `Over.eraseRun`
as in the mismatch rule. This order requires safety on both sides.
Deadlock is a separate field. No fairness or ownership premise is used.

## What initialization preserves

For each live address, [`Clocked`][bounds] requires a consecutive
history and an upper bound of its last timestamp on **every** thread,
lock and message clock for that address. This includes old publications
at other cells. `Clocked.step` proves preservation for every physical
`RPoolStep (Atomic.mach A)`. Allocation uses freshness for the views
and memory. Atomic writes extend the chain at its end. Ordinary writes
and unshare may choose a later time and replace the history by a
singleton. Free removes the cell. Thus consecutive does not require
starting at 1, and clocks for absent cells need not be zero.

This is a necessary invariant of reachability from empty memory. It
does not characterize reachability or imply visibility. `discard_at`
weakens the clock bound to the single addressed coordinate, still
requiring consecutive histories throughout memory. The
[arbitrary-gap example](cas-view-refinement.md#where-the-rule-stops)
can add a reply after erasure.

## Why schedules still match

Let `k` be the old last timestamp. Success writes at `k + 1`.
The caller's new clock is strictly above `k`. An upper reader past
`k` cannot select the old copy. At this address we match an accessible
upper time `t` with `t - 1` below. Elsewhere we match the same time.

| Result | What makes the comparison work |
| --- | --- |
| `success_shift` | The new publication includes the old last view. Earlier saved clocks may lag. Later clocks at the repeated address must leave room for the extra tick. |
| `Memory.same_heap`, `Memory.support` | Last values agree. Every lower message has an upper counterpart covering its names, so allocations can reuse the upper run's fresh choices. |
| `Shift.step`, `Shift.reaches` | Same control, related views and histories, and **all upper threads past `k`**. Fork copies a view, joins and lock transfers preserve the comparison. A surviving thread's clock never decreases. |
| `Shift.refines` | Replay each step of any interleaving from a safe lower pool. The [divergence proof][runs] relates the next states within a coinductive set, including threads at bottom. |
| `ErasedLe.framed_exit`, `discard_total` | Project the direct partial post and the original frame through heap erasure, choosing a representative fresh for any specified finite set. A direct total triple also excludes divergence and deadlock of the prefix at this input. |

For the post, the satisfying view and owned history belong to a
**direct** representative. They need not describe the prefixed raw exit.
`success_changes_post` proves that even a post ignoring the view can
separate them. Immediate return satisfies a total triple preserving
the original owned history. After any successful repetition, the
corresponding partial triple fails with an empty frame.

## Fork timing matters

The [scheduled examples][examples] start with an atomic allocation of 0.

| Program after allocation | Result |
| --- | --- |
| Fork an ordinary reader, parent returns | Safe for every allocation choice. |
| Repeat 0 by CAS, then fork the reader | At the witnessed allocation at time 1, CAS succeeds at time 2. The child inherits time 2. The program can finish and satisfies erased inclusion. |
| Fork the reader, then repeat 0 in the parent | Schedule the parent first. The child still has time 1. Ordinary read requires time 2 and faults. |

`Examples.fork_timing` exhibits a common allocation step from empty
memory for all three programs. `Examples.interference` refutes
fault-sensitive inclusion for the last program against the first,
already at empty memory and zero view. This physical test mixes
ordinary and atomic access. It makes no claim of validity under a
shared-token protocol or of failure in a typed context.

## Reproduce

```lean
import Silmaril.SSA.CASTimestampCollapse.Thms

open SSA SSA.RAV SSA.CASViewRefinement SSA.CASTimestampCollapse

example :
    ∃ l : ℕ,
      let V := RA.View.pt l 1
      let m := CASTimestampCollapse.Examples.initial l
      Pool.OutLe (observed (start (CASTimestampCollapse.Examples.early l) V) m)
        (observed (start (CASTimestampCollapse.Examples.direct l) V) m) := by
  obtain ⟨l, _, _, _, cmp, _⟩ := CASTimestampCollapse.Examples.fork_timing
  exact ⟨l, cmp.observed_le⟩
```

The [named clients][clients] cover initialization, framed posts,
fork timing, and totality with a failing raw post.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.CASTimestampCollapse.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/cas-timestamp-collapse/Client.lean
lake env leanchecker --fresh Silmaril.SSA.CASTimestampCollapse.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 CASTimestampCollapse
```

## Source and scope

Krishnaswami's `notes/concurrent/ra/cas.md` at
`efc4d371f26243b144b542219110dfae3b6fc4c4` discusses larger views in
§1 (lines 105–106), proposes inclusion for failure in §5.4 (820–822)
and separates equality in §8.1 (1196–1200). Its SHA-256 is
`16529c7354ae7d2a9e8c1918cf67489c33cb2e53890d002581bbbd92e0311e17`.
His `lean/SSA/RA/{Act,Hist,Mem,View,Sched,Out,RelabelPool}.lean` and
`lean/SSA/RA/Atomic/{Act,Hist,Chain}.lean` are unchanged from
[`689b6d0e`](../krishnaswami-atomic-erasure.md).

The clock invariant, success simulation, projected triple consequences
and fork test are independent Silmaril results on the published
instances. They give no reverse inclusion, unrestricted contextual
rule, ghost assertion preservation or read-only effect for CAS.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/CASTimestampCollapse/Thms.lean
[defs]: ../../../../Silmaril/SSA/CASTimestampCollapse/Defs.lean
[bounds]: ../../../../Silmaril/SSA/CASTimestampCollapse/Initialization/Defs.lean
[init]: ../../../../Silmaril/SSA/CASTimestampCollapse/Initialization/Thms.lean
[runs]: ../../../../Silmaril/Proofs/SSA/CASTimestampCollapse/Runs.lean
[examples]: ../../../../Silmaril/SSA/CASTimestampCollapse/Examples/Thms.lean
[clients]: ../../../../tests/ssa/cas-timestamp-collapse/Client.lean
