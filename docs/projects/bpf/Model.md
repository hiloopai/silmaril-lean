# BPF execution models

[Definitions](../../../Silmaril/Machine/BPF/Model/Defs.lean) and
[theorems](../../../Silmaril/Machine/BPF/Model/Thms.lean) are in
`Silmaril.Machine.BPF.Model`. They use Lean core. This is a parameterized
semantics for comparing models of BPF programs. It specifies no instruction
decoder, Linux helper, verifier algorithm or kernel memory model.

## Connecting a VM

* Supply a program type `P`, input type `I` and support predicate. Support is
  a declared domain, independent of acceptance and of whether a run exists.
  Use separate profiles for different instruction subsets or ABI assumptions.
* `VM.next` maps a program and local state to an internal transition, a request
  with a resume function, or a stop. `Env W Q A` relates the old world and query
  to a reply and new world. Use a sum for success and error replies. No reply
  means blocked. A reply that stops execution can resume into a local state
  recording the pending result.
* `VM.profile` takes a relation on initial local states and worlds for each
  program and input. Pin the context in the input when comparing runs for
  the **same** packet, map contents or other initial conditions.
  Alternatively, supply arbitrary relational steps and finals to `denote`.
  Lower-level systems can be run on any program. The profile gates runs by support.
* For classic BPF, a fixed read-only context can travel with the local state.
  Preserve defined drops as ordinary outcomes. For extended BPF, expose
  external calls and shared accesses as requests. Reserve `.ub` for violations
  explicitly classified as undefined by the adapter. A defined error can be
  a reply, a return or a `.faulted` result. Fuel exhaustion alone witnesses
  neither a final result nor an infinite execution.

These are integration contracts. Correspondence with either executable VM
and soundness of any particular verifier remain separate proof obligations.

## Observations and progress

`System.Runs` requires a finite `Path` to a designated final result, or a
single infinite path witnessing every label in a stream. The VM records
`none` for each internal step and `some (query, answer)` for an exchange.
Silent loops therefore diverge. Success includes the final world. Faults
retain their payload, and UB retains the exact prior labels. Neither failure
adds a label for the stop itself. Raw comparison is sensitive to step counts.

A blocked state without a final result contributes no run. `Env.Total` suffices
for progress of both VM systems. `System.Progress.exists_run` uses classical
choice for the infinite case. With support and an initial state per input,
`denote_nonempty` gives `Profile.NonemptyOn`. This is existence, with no
promise of termination, fairness or success. Nonemptiness alone does not
exclude other blocked branches.

`Erased` replaces UB after a prefix by all UB-free finite or infinite
continuations of that prefix. Initial UB permits every UB-free run. Erasure
is monotone and leaves UB-free sets unchanged. The safety theorems use the
**raw** tagged runs. Erasure loses evidence of UB.

## Order, lattice and safety

Read `impl.Refines spec` as `impl ≤ spec`. The implementation covers every
supported specification program and allows a subset of its runs on each input
there. Extra implementation programs are unconstrained. With support fixed,
this is pointwise inclusion. `Profile.observe` takes the direct image into a
common observation type and preserves refinement. A lossy observation can
identify profiles that differ on raw runs.

On concrete machines this comparison through denotation is a preorder.
Mutual refinement identifies exactly equal profiles by `Refines.antisymm`.
Thus the quotient by mutual refinement is represented by the **image** of
denotation. No quotient of states or executable code is required.

The complete lattice is on **all** extensional profiles `Profile P I B`.
The field `within` excludes stray behaviors outside support. The order laws
and `sup_refines` / `refines_inf` prove the universal properties for arbitrary
families, without a Mathlib typeclass dependency.

| Bound | Support | Behaviors on supported programs |
| --- | --- | --- |
| `sup` | intersection | union |
| `inf` | union | intersection over members that support the program |
| Empty `sup` (bottom) | all programs | none |
| Empty `inf` (top) | no programs | none |

Realizable profiles of a chosen VM need not form a lattice.
`no_nonempty_lower_bound` shows that two specifications requiring disjoint
behaviors on a shared input admit no common implementation with a run there.

`Profile.Sound accept m` requires support and absence of UB for every
program accepted by an independent predicate `accept : P → Prop`.
`denote_safe` gives an invariant rule. Neither definition guarantees freedom
from defined faults. For fixed VM and initialization, restricting the environment
to happy replies gives `happy ≤ full` for both single and concurrent execution.
Universal properties, including safety, transfer **from full to happy**.
The reverse implication fails even if the restricted profile has a successful run.

## Interleaving

`VM.concurrent` takes a family of programs indexed by thread. Each transition
names one thread, changes only its local state and passes the one shared world
to the next transition. Each request and reply is atomic at this granularity.
All locals must return for global success. An enabled fault or UB can end
the run when selected. Other threads may still step before that selection.
No fairness, weak memory, preemption inside an exchange or interference from
unmodeled actors is implicit.

`Simulation.runs` transports finite and infinite executions through explicit
maps of states, labels, returns and faults. `denote_refines` uses matching
observations and compatible initialization. `VM.embed`, `VM.unembed` and
`VM.singleton_iff` give exact one-thread correspondence after tagging by
`Unit`. Safety in isolation does not establish safety under interference.

## Evidence and sources

[Checked vectors](../../../Silmaril/Proofs/Machine/BPF/Model/Vectors.lean)
include two orders of a 64-bit fetch-add on one cell. They swap which thread
gets 7 or 8, leave 9, and exclude a stale second read. A separate vector
checks wraparound. Others cover silent divergence, UB prefixes, incompatible
constant specifications, and a synthetic reply precondition that fails only
in the full environment. This precondition has no Linux helper interpretation.

* [RFC 9669, §§2.4, 4.3.1, 5.3](https://www.rfc-editor.org/rfc/rfc9669.html)
  describes conformance groups, helper calls and atomic operations. The cell
  models the old-value and update effects of 64-bit `ADD | FETCH` with addend
  one. It omits instruction encoding, addressing, alignment and registers.
* Linux v6.18 [bpf.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h)
  and [filter.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/filter.h)
  define distinct UAPI representations. The RFC concerns extended BPF. Neither
  source prescribes this order, UB policy or scheduler.
* The conventions follow [Behaviour](../../../Silmaril/Machine/Behaviour/Semantics.lean)
  for actual divergence, [UBTrace](../../../Silmaril/Machine/UBTrace/Defs.lean)
  for prefix erasure and [MulticoreVM](../../../Silmaril/Machine/MulticoreVM/Defs.lean)
  for named interleavings. Those Mathlib APIs respectively abstract away labels,
  omit separate return/fault payloads and run finite schedules. This core-only
  model has no proved translation to them.

Run these commands from the root with the pinned toolchain and dependencies.

```sh
lake build --wfail +Silmaril.Machine.BPF.Model.Thms +Silmaril.Proofs.Machine.BPF.Model.Vectors
lake env leanchecker --fresh Silmaril.Proofs.Machine.BPF.Model.Vectors
```
