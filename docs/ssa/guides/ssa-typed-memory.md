# Typed concurrent SSA on whole cells

**Neel Krishnaswami** wrote *SSA v2* and *The concurrent calculus*.
The [notice](../../../NOTICES/KrishnaswamiSSA/README.md) records attribution
and provenance for revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
This direct specialization and its proofs are new Silmaril work. They
leave the pinned development unchanged.

Import [Silmaril.SSA.MemoryDialects.Typed.Thms](../../../Silmaril/SSA/MemoryDialects/Typed/Thms.lean).
The result is finite partial correctness for the standard heap model.
The [whole-cell dialect guide](ssa-memory-dialects.md) specifies each
machine, the ordinary race test and the UB conventions.

## From a typing derivation to a machine observation

Names are relative to `Silmaril.SSA.MemoryDialects.Typed`. The source
prefix `SSA` in Lean refers to the pinned port. `I` is `SSA.Std.model Nat`
and `T` is `SSA.Std.thr Nat`. The bridge works on the source terms and
trees directly. It introduces no new region or label syntax.

| Source judgment or client evidence | Entry point | Result |
| --- | --- | --- |
| Standard partial `CDer` for a region at environment `γ` | `derived_region` | `Sound` for `St.init (Tree.forget (r.den γ))` |
| Standard partial `CDer` for a label at argument `a` | `derived_label` | `Sound` for `St.init (Tree.forget (t.den γ a))` |
| Standard total `CDer` for a closed region with one exit | `derived_total` | `Sound` for the total post, no source pool divergence or deadlock |
| Semantic validity, including validity obtained with different effect rules | `valid_region`, `valid_label`, `valid_total` | The same conclusions |
| A scheduler triple for the standard model | `transfer` | `Sound` for its pre-heap and post |
| `Sound` and SC prefix race freedom | `Sound.program` | `Guarantee` at each finite observed endpoint |
| `Sound` and a certificate for one word | `Sound.owned` | `Guarantee` for that word |

The partial judgments allow arbitrary contexts and exit types. Start with
`mainPart h`, the heap `h`, empty thread and lock tokens, and obligation
`obs(⊤, ∅)`. It must satisfy the region precondition or the incoming
label type. The total judgment asks for `obs(⊤, ∅) ∗ Q` at the exit.
`standard_valid` discharges the contracts of the standard actions and
the hypotheses about equality and effects using `Std.teqEq`. This
includes both effect-equality rules. It does not transport contextual
equivalence or identify the different semantics of effects.

Join `h` with an arbitrary disjoint frame `g` to form `w`. The starting
dialect world must decode to `w.val`. Use `start w` and `decode_start`
for an ordinary heap and a single main thread. A `Schedule` consumes
events from the **current source continuations**. Load replies, including
ones supplied by weak memory, select those continuations. The separate
`Base.observe` premise runs the chosen memory machine. For a stopped
program require both `σ'.Done x` and `s'.control.done`. The first can
already hold before all physical finish events have been issued.

[Guarantee][defs] identifies the endpoint heap pointwise after decoding,
excludes tombstone loads, proves that the source pool reaches this exact
scheduler and store, and excludes a source fault there. On `σ'.Done x` it
proves an actual `I.M.withSched.Exits (SSA.run σ)` with these private
names, result and heap. Its framed post uses equality of nominal
`Res.mk` outcomes. The chosen representative avoids the frame's support
and the postcondition. Its heap splits into the original frame and a
heap satisfying the post. `Machine.plus` asks that the main thread
have a subpart satisfying the exit assertion. It allows resources to
remain elsewhere.

## Machine correspondence

[Issue.reflect and Schedule.replay][replay] prove the simulation.
At a read, write or free, an absent location in the source would
give a `PoolFault`. Source typing excludes this fault even when the
target still maps a tombstone. The SC step determines the read value
or the update. Allocation constructs the source nominal outcome,
including the support and disjointness obligations. Control actions
match their source `PoolStep` constructors. The [logic proof][logic]
uses pool adequacy and applies the source triple to the resulting exit.

| Action | Translation and restriction |
| --- | --- |
| Read and write | One ordinary cell contains a number or a name. |
| Allocate | The chosen address is outside the source scheduler, store and value supports and the reserved atomic set. The dialect also requires an unmapped slot. |
| Free | Store a tombstone as an ordinary write. It participates in races and can be buffered. Decoding erases the cell. The physical address cannot be reused. |
| Choice | Either source branch is allowed. Issue a local fence, which drains the issuing FIFO on TSO. |
| Fork and create mutex | Use the source's nominal freshness checks. Main has ID 0. Child name `j` has ID `j + 1`. The dialect rejects reuse. |
| Acquire, release, destroy, join and detach | Keep the source checks as well as the dialect checks, including owner-only release. The source pool alone checks whether the lock is held. |
| Finish | The source tree must have ended. The dialect drains the thread and records its exit. The source state stays unchanged. |
| CAS | Optional auxiliary steps on separately reserved atomic cells. The chosen dialect checks the operands and success bit. They have no source result and leave the decoded store unchanged. |

There is no CAS action in `Std.prog1`, `Std.prog2` or the standard
signature. `Examples.cas_does_not_publish` checks a feasible SC
execution where the consumer successfully compares the producer's
atomic flag value, yet the ordinary data accesses still race.
An SC CAS and local drainage alone give no cross-thread edge in this
dialect. Publish ordinary resources by fork, finish/join or a lock
handoff. This model gives no rule for a source program branching on
a CAS result or transferring ownership via an atomic flag.

## Race freedom and UB

A base is SC, FIFO TSO or the ranked release/acquire dialect. Use
`none` for its base observations, `some .writes` for write/write UB
and `some .conflicts` for read/write and write/write UB. The test
compares distinct-thread ordinary accesses at the same address and
uses directed happens-before links. Two reads are safe. The endpoints
include control and the entire physical heap. TSO endpoints are
drained. RA endpoints take the latest modification per cell.

`DRF` requires conflict freedom of every **SC-feasible finite prefix**
of the source client. A completion can retain a first racing request
while changing its read reply and everything afterwards. `admits`
proves that a schedule always admits the prefix ending at an alternative
reply to that request. The schedule even accepts a tombstone reply as
a dummy zero at this stage. `Guarantee.replies` excludes it on actual
safe observations. No continuation after a changed reply is assumed.
By the common-top theorem a completed observation either replays in SC
or contradicts SC prefix DRF. [DRF.observe_iff and DRF.feasible][api]
therefore give equal endpoint relations and exclude racing prefixes
even when a TSO queue is still pending. This also rules out a program
triggering may-UB on some other feasible prefix. A certificate for
just one word does not give the latter conclusion.

## Discharging the condition

[Guarded][guard] checks erased tree structure for **all** replies. One
token covers all ordinary addresses, including fresh slots. A free
mutex holds it. Creation and release deposit it, acquisition and
destruction take it back. In passing mode fork gives it to the child,
an exiting thread must have it, and join obtains it from the result
slot. Otherwise fork keeps the parent's permission and the child
starts without it. [Guarded.owns and Guarded.drf][owns] construct the
certificate for each SC schedule, tracking live peer continuations,
free locks and joinable results. This rule starts without auxiliary
cells. It is deliberately sufficient and restrictive. Clients with
independent cells or multiple simultaneous invariants can instead
supply per-address certificates via `drf_of_owned`, or prove `DRF`
directly. Typing alone is not taken to imply this extra condition.

[The examples][examples] normalize the **original** two region
denotations. They establish race freedom for any starting heap and
construct executions from an empty heap, including private names,
both finishes and free. Each witness has one common endpoint for all
nine base/policy pairs, with empty decoded heap and a source exit.

* `passing_drf`, `passing_runs` and `passing_returns` cover
  `SSA.Std.prog1`. The child updates the transferred cell. Every
  observed exit returns 1, even with a disjoint initial frame.
* `locking_drf`, `locking_post` and `locking_runs` cover
  `SSA.Std.prog2`. The source proof splits a lock share. Main first
  returns 0, child first returns 1. Both orders have witnesses. The
  universally transferred post is the source's `emp` post.
* `locking_read` and `prog2_returns` prove the stronger claim in the
  prose of `Std/ExampleLock.lean` for the **source** pool and scheduler.
  The [new proof][bit-proof] maintains the domain of the initial frame.
  Outside that domain every mapped cell contains a bit. Each step
  preserves these facts and a corresponding property of every live
  continuation. A pending read targets an address outside the frame
  and source fault freedom ensures it is mapped. Nominal renaming
  preserves numbers. `locking_returns` bounds every observed exit for
  any initial heap. `locking_values` combines that bound with both
  witnesses to give exactly `{0, 1}` on complete executions from the
  empty heap, for every base and policy.

## Source correspondence and boundaries

Source paths relative to `lean/SSA/` at the cited revision are
`Conc/{Term,Valid,Closed,EffStd}.lean`, `Thread/{State,Pool,World}.lean`
and `Std/{Model,Specs,EqTEqEff,Example,ExampleLock}.lean`. See also
`notes/concurrent/model.md` §§5.2, 5.5–5.8 and
`notes/concurrent/theorems.md` T1′. The [dialect guide][dialects]
records the antecedents of the memory and lock protocols.

This is a finite refinement into the source on the supported events.
The scheduler client has no rule for inhaling, exhaling, observing or
generating ghost names. There is no claim that every source run is
representable, that the target can always find a fresh address, or
that the target terminates or is deadlock-free. In particular the
stronger release check, lack of recycling, silent flushes and auxiliary
polls matter for progress. The nominal RA scheduler, institutional
adapter, byte-level Sail semantics and MachineIR lowering are separate
from this result.

## Check locally

```sh
lake --wfail build +Silmaril.SSA.MemoryDialects.Typed.Examples.Thms
make check-source
SILMARIL_REPLAY_MODULE=Silmaril.Proofs.SSA.MemoryDialects.Typed.Examples lake env lean tools/compiler-explorer/Replay.lean
```

Import the examples header to inspect transitive axioms, for example
`#print axioms Silmaril.SSA.MemoryDialects.Typed.derived_region`.
`make check` runs the repository-wide build and executable regressions.

[defs]: ../../../Silmaril/SSA/MemoryDialects/Typed/Defs.lean
[api]: ../../../Silmaril/SSA/MemoryDialects/Typed/Thms.lean
[replay]: ../../../Silmaril/Proofs/SSA/MemoryDialects/Typed/Replay.lean
[logic]: ../../../Silmaril/Proofs/SSA/MemoryDialects/Typed/Logic.lean
[guard]: ../../../Silmaril/SSA/MemoryDialects/Typed/Ownership/Defs.lean
[owns]: ../../../Silmaril/SSA/MemoryDialects/Typed/Ownership/Thms.lean
[examples]: ../../../Silmaril/SSA/MemoryDialects/Typed/Examples/Thms.lean
[dialects]: ssa-memory-dialects.md
[bit-proof]: ../../../Silmaril/Proofs/SSA/MemoryDialects/Typed/Examples.lean
