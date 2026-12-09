# BPF invocations with private stacks

[Defs](../../../Silmaril/Machine/BPF/Isolation/Defs.lean) and
[Thms](../../../Silmaril/Machine/BPF/Isolation/Thms.lean) define
`Silmaril.Machine.BPF.Isolation`. This is a separate interleaving
profile for the decoded [Extended VM](Extended.md). The original
[Semantics](Semantics.md) shared-address-space profile remains available.

## Execution contract

`profile support cfg env` takes a family of programs and an input consisting
of a common incoming world and a context address for each thread. `start`
uses `Extended.initial` for every thread. R1 receives that address, R10
points to the end of frame zero, and the frame starts uninitialized.
Other reserved frames are initially unmapped. The shared world retains its
incoming bytes even at the reserved addresses.

The [Model](Model.md) scheduler selects one active thread per instruction.

1. `view` reads reserved addresses from the selected local snapshot and
   everything else from the current shared world. The reserved interval
   is [2³², 2³² + 4096), covering all eight VM frames.
2. Dispatch one Extended instruction. An external call sees this view.
   Its reply must satisfy `env` for the actual request and can replace the
   world. With no admissible reply, that instruction is blocked.
3. Save the full result in the selected local state. Commit the new packet,
   host state and non-stack bytes. The shared stack slots remain unchanged.
   A saved copy of non-stack data is never authoritative on the next fetch.

An instruction and its exchange are indivisible. Stops remain pending until
global return or selection of a fault. A stopped thread cannot take another
instruction. There is no fairness, weak-memory or real helper atomicity
claim. The address range and scheduler are modeling choices.

`step_parts` relates each transition to `Extended.Step`. `view_private`,
`view_shared`, `other_stack` and `shared_stack` prove the byte selection
and preservation rules. Separation is about which memory cells a step can
overwrite. Programs and helpers can copy data into shared storage, and
traces contain private states. There is no confidentiality theorem.

`singleton_iff` characterizes the one-thread profile exactly by the
ordinary sequential Extended profile, including divergence and external
exchanges. The labels receive a unit thread tag. On return, `sharedReturn`
restores the incoming reserved bytes in the **shared** world. The last
instruction label retains the entire terminal state, including the final
private stack. There is no restriction on the program for this theorem.

## What the checker guarantees

`sequential` and `profile Safety.FaultFree` use a semantic support predicate
independent of checker fuel. It excludes every bounded relational VM fault
from standard entry over all configurations, worlds, contexts and allowed
replies. `check_supported` and `accepted_supported` prove support membership
from [Safety](Safety.md) acceptance. `sequential_sound` lifts the sequential
checker theorem to the profile. A different support predicate needs its own
coverage proof.

Sequential fault freedom alone gives no assumption about interference.
The concurrent proof uses `Safety.models` and the checked certificate.
It tracks a reachable fact in the certificate together with a proof that
each byte that fact records as initialized lies in the private range.
Stores preserve confinement by their checked span. Consequently
`Safety.Covers` survives replacement of arbitrary non-stack bytes, packet
and host state. Certificate closure supplies a covering fact for the next
state. Unscheduled threads retain their locals.

* `checked_thread` rules out a pending fault at every reachable prefix for
  a checked thread, even with unchecked peers. `checked_core` shows that
  an active checked thread can only fetch a core instruction.
* `checked_returns` excludes UB and defined rejection in every finite
  outcome when all threads pass. `concurrent_sound` proves support and
  UB safety for **all** interleavings, without a schedule or step bound.
* `checked_env_iff` proves independence from the allowed external replies
  for all-checked families. The checker excludes reachable helpers and
  kfuncs. `sequential_nonempty` and `checked_nonempty` establish existence
  of a run per supported input, even with an empty reply relation.
  Unranked acceptance permits loops. No termination or fairness follows.

## Execution evidence

`turn` wraps `Semantics.turn`. `schedule` runs a finite list of thread
choices with a fixed oracle. `schedule_path` requires oracle admissibility.
`schedule_allows` also requires support and a global final result.

[Vectors](../../../Silmaril/Proofs/Machine/BPF/Isolation/Vectors.lean)
run two checked copies of store, load and exit. Both store before either
load, using the same R10 − 1 address in either store order. The returns
are 13 and 29 and the shared slot retains 99. A synthetic helper in an
unchecked peer replaces its whole world between store and load. The
checked thread still reads 13, while shared bytes, packet and host state
reflect the reply. Another checked program takes a backward jump forever.

[RFC 9669 §5.1](https://www.rfc-editor.org/rfc/rfc9669.html#section-5.1)
specifies regular memory instructions. The Linux v6.18
[UAPI](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h)
defines register and instruction fields. Neither source specifies this
scheduler or proves correspondence with a kernel or JIT.

Use the pinned root toolchain and dependencies.

```sh
lake build --wfail +Silmaril.Machine.BPF.Isolation.Thms +Silmaril.Proofs.Machine.BPF.Isolation.Vectors
lake env leanchecker --fresh Silmaril.Proofs.Machine.BPF.Isolation.Vectors
```
