# Open non-atomic release/acquire pools

**Five SC observations suffice when the observer sees erased resources.**
[Neel Krishnaswami][credit] proposed RA-R2 in *ssa-v2*,
`notes/concurrent/total-runs.md`, P5 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`. The proposal leaves the
observation of views open. Silmaril supplies the [open system][system],
observer protocol, order and proofs here. They extend the
[RA-R1 validity interpretation](ra-erased-runs.md) without changing
Krishnaswami's machines or his closed scheduler.

## What moves and what can be observed?

A state has a known name set, an annotated SC pool, an observer control
state, one RA memory and a view per slot. Each pool memory instruction
takes an actual `R.MR.ActStep` on the whole memory at its thread's view.
The token, formula and freshness checks still govern synchronization.

| Operation | View transfer |
| --- | --- |
| Create or release a lock | Publish the actor's view with the protected part. |
| Acquire or destroy a free lock | Join the published view into the actor's and clear the lock view. |
| Fork a pool child | Copy the parent's view to the child with the split part. |
| Stop and join | Save the stopping view with the deposited part. The joining agent takes its maximum with this view. |
| Detach | No acquire. A detached pool stop collects into the inaccessible rest. |
| Return and continue | Publish with the outbox result. The collecting observer acquires that view. |

The [observer][routes] is one agent. It can operate on the actual lock
and thread table. Its fork keeps both tokens and the resources on the
observer side and initializes the entry's view. Its stop publishes the
deposit, unless the entry is gone. It can join a child stopped by the
pool. Synchronization transfers views even if the payload is empty.
`thread_moves`, `observer_moves` and `conserved` prove the resource
equations and preservation of the entire erased heap.

On each quiet edge a [plan][history] selects one of two interpretations.

* `.act k a b` executes a native instruction and requires response `b`.
  `Compatible` checks SC local safety, argument and result supports,
  and the advertised step beside every frame compatible with both
  endpoints. The control states can record the request and response.
* `.exchange` models the arbitrary change of owned memory allowed by
  `Pool.Move.quiet`. An unchanged part stutters. Otherwise the observer
  imports a lifted replacement of **its part only**, joins in the
  initial view for that part and keeps the other histories. This is
  an abstract boundary operation. It makes no claim that a program
  can perform an arbitrary exchange. `external` uses it on all quiet edges.

## The comparison

Import [`Order.Thms`][order] for the pool API in `SSA.RAOpenRuns`.

| Result | Scope |
| --- | --- |
| `initial`, `start` | Each fitting named singleton with `ValidRuns` and an admissible stop post has an initial history. Any `Current` history works. |
| [`lift_turn`, `lift_visit`, `ready_reach`, `no_fault`][sim] | From a named, SC-sound pool and a current history, every SC transition lifts with the same names and mark. Every RA successor preserves the invariant. No reachable annotated or native thread fault. |
| `reach_iff`, `shows_iff` | Exact finite reachability after forgetting the history. Agreement on final pools and observer states, covered states, subsequent internal divergence, infinitely many marked moves and joint deadlock. |
| `poolLe_iff`, `replace` | At any fixed compatible observer compare two ready pools, even with different initial histories. Replace one ordered thread in a sound pool when the replacement pool is sound too. |
| `leR_iff` | On the RA-R1 validity domain, the [open RA order][defs] equals `Pool.LeR`. Reflection uses `external` to test every SC observer. |

`Current` requires exact erasure to the product, currency separately
on each owned part, and support of the history and views within the
known names. It does not require the observer's view to be current on
a worker's part. The support bound lets a fresh SC name stay fresh
for the history. `start` derives SC soundness from validity on runs.
The [simulations][sim] follow successors from the **reached** history.
They preserve internal steps, bottom and marked moves coinductively.
`dead_iff` reflects enabledness of both sides of the pool boundary.

## Use a derived equation

[The contextual API][context] lifts standard region and label derivations
at either flag. `Equation.holed` substitutes in Krishnaswami's run-typed
program grammar, including stopping programs. `Equation.closed` compares
the original [closed RA outcomes](ra-run-contexts.md) under I0, which
rules out a defined empty set of base-action outcomes. The open results
need no I0. The one-way forms are `holed` and `closed`.

```lean
module
import Silmaril.SSA.RAOpenRuns.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC SSA.RunEffects.TotalInvariant

example : RAOpenRuns.Equation (RAV.overT ℕ) T.sem (regTy post pre) ∅
    (regFill parallel) (regFill serial) :=
  RAOpenRuns.regionEq (RAV.overT ℕ) equation
```

## Tests and limits

The [client][client] puts Krishnaswami's N6 fork/join and subsequent
read beside a writer on a disjoint cell. After a timestamp-advancing
write, the program can return its zero cell, the observer can make
infinitely many marked writes, and no continuation faults. The G4
half-share lock test distinguishes opposite acquisition orders at a
particular observer endpoint. The G1 derivation gives both open
refinement directions and closed scheduler equality.

The five observations forget clocks. In `concurrent` and
`exchange_stutters`, two plans on the same observer have identical
observations but differ on whether one move can advance its timestamp.
This separates **plans**, without asserting a counterexample between two
programs under a fixed plan. The theorem does not characterize arbitrary
clock-reading observers, atomic histories, or the order obtained by
quantifying only over executable observers. It makes no fairness claim.

```sh
m=Silmaril.SSA.RAOpenRuns.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunCong.Closed.Examples.Thms +Silmaril.SSA.Refinement.OpenLock.Standard.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/ra-open-runs/Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RAOpenRuns
```

The public inputs include Krishnaswami's `lean/SSA/RA/{Over,Inv,Sched}.lean`
at [`418a92e2`](../../guides/ssa-krishnaswami-dec16.md),
`lean/SSA/SC/Thread/PoolLeR.lean` at [`1df3cb17`](../krishnaswami-run-safety.md)
and `lean/SSA/SC/Thread/PoolHolesRuns.lean` at
[`990f4482`](../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolHolesRuns/Thms.lean).

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[routes]: ../../../../Silmaril/SSA/RAOpenRuns/Transfer/Defs.lean
[history]: ../../../../Silmaril/SSA/RAOpenRuns/History/Defs.lean
[system]: ../../../../Silmaril/SSA/RAOpenRuns/Simulation/Defs.lean
[sim]: ../../../../Silmaril/SSA/RAOpenRuns/Simulation/Thms.lean
[defs]: ../../../../Silmaril/SSA/RAOpenRuns/Order/Defs.lean
[order]: ../../../../Silmaril/SSA/RAOpenRuns/Order/Thms.lean
[context]: ../../../../Silmaril/SSA/RAOpenRuns/Context/Thms.lean
[client]: ../../../../tests/ssa/ra-open-runs/Client.lean
