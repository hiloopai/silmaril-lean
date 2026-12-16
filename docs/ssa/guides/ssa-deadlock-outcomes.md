# Deadlock in Neel Krishnaswami’s concurrent SSA

**Neel Krishnaswami** designed and formalized the thread calculus, scheduler,
nominal results and separation logic in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[public notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[guide to the pinned port](ssa-krishnaswami.md). The new definitions and
proofs here develop decision 30 of `notes/lab-assertions-fork.md` §9.
The original definitions, equations and proofs remain unchanged.

For the open-pool order, see [thread replacement and return rigidity](../ssa-v2/comparisons/observations.md).
The test there asks whether the pool and its environment are jointly blocked.

## Why record a blocked run?

Two threads take two locks. In both versions each thread releases the second
lock and then the first, using the original lock names. Only the child's
acquisition order changes.

| Main acquires | Child acquires | Possible outcomes |
| --- | --- | --- |
| ℓ, m | ℓ, m | Return unit with the initial world |
| ℓ, m | m, ℓ | The same return, or deadlock |

In the second row each thread can take its first lock before either takes its
second. A serial schedule can still finish. Neither version can fault or
diverge. Krishnaswami's `Machine.out` gives the same result for both.

[The lock theorems](../../../Silmaril/SSA/DeadlockOutcomes/Locks/Thms.lean)
check this example from `notes/concurrent/equations.md` §4.12.
`Locks.program_outcomes` starts with a single thread, creates two fresh
locks and forks. It proves the table for every base machine and world.
The child stops, the main thread returns, and the scheduler requires both
to have ended. The example leaves the handle unused and does not destroy
the locks. The proof inverts and constructs every possible pool step.
After the fork it checks both scripts by kernel reduction. A cutoff or
invalid release invalidates the check. Before the fork it accounts for
every choice of fresh names.

`Locks.swap_counterexample` proves the old scheduler equality and the new
inequality for equivariant machines. `Locks.swap_triples` proves partial
correctness of both programs and total correctness of exactly the first,
with unrestricted pre- and postconditions. These are operational theorems
about closed scheduler trees. They do not assert a typing derivation or
contextual equivalence of annotated versions of the example.

## Closed observations

All names below are in `SSA.DeadlockOutcomes`. Import
[`Silmaril.SSA.DeadlockOutcomes.Thms`](../../../Silmaril/SSA/DeadlockOutcomes/Thms.lean)
for the core API. It extends `lean/SSA/Run/Defs.lean`,
`lean/SSA/Thread/Pool.lean` and `notes/concurrent/model.md` §§5.5–5.8.

| Tag | Witness in `pool M σ w` |
| --- | --- |
| `.exit r` | A finite `PoolExits` with nominal result `r = Res.mk B (x, w')` |
| `.diverge` | `PoolDiverges`, including a thread at bottom or infinitely many steps |
| `.deadlock` | Finite reachability of `PoolStuck` |
| `.fault` | Finite reachability of `PoolFault` |

These are possibilities. A fault can coexist with other observations.
`PoolStuck` includes both an unfinished pool with no enabled thread and
an enabled base action with outcome set `some ∅`. Another thread can step
in the latter case. Only the first case guarantees `disabled_only`.
A base action returning `none` faults. A thread at bottom is enabled.

- `pool_unfold` decomposes an observation into an immediate one or one
  after a pool step, binding that step's private names in an exit.
  Divergence retains the source's greatest fixed point.
- `outcomes_run` identifies scheduler and pool observations under
  equivariance. `legacy_outcomes` and `legacy_pool` recover the original
  fault mask, discard deadlock and encode divergence as the inner `none`.
  In the absence of faults, `eq_iff_legacy` says precisely when the old
  equality lifts. The two programs must agree on possible blocking.
- `pool_nonempty` and `legacy_empty_iff` additionally assume no invention
  of names. A nonfaulting empty legacy set then means the new set is
  exactly `{.deadlock}`.

Decision 30 leaves the direction of refinement open. Inclusion compares
every tag forwards. `Below` compares deadlock backwards and every other
tag forwards, making `{.deadlock}` least. Mutual comparison in either
order gives set equality (`below_both_iff`). `Locks.swap_orders` shows
that the directions really differ. Only inclusion automatically transfers
total correctness from the larger set to the smaller one.

## Triples and total programs

`framed Q g` requires a representative of an exit that preserves frame
`g`, satisfies `Q`, and binds names avoiding both. The following exact
characterizations quantify over every initial split with the owned part in
the precondition.

| Theorem | Allowed observations |
| --- | --- |
| `triple_iff` | Framed exits, divergence, deadlock |
| `partial_nb_iff` | Framed exits and divergence |
| `tripleTotal_iff` | Framed exits only |
| `pool_total_iff` | A nonempty set of framed exits, under equivariance and no invention |

Here partial correctness with nonblocking excludes **every** blocked run.
The weaker existential condition of having an exit or a divergent run
allows the second row of the lock example. `outcomes_bot` gives the
singleton divergence set, separating even all-runs nonblocking from total
correctness. See [closed-pool safety](ssa-closed-pool-safety.md) for the
distinction between nonblocking interpretations in the effects system.

`typed_total` applies `CDerOn.run_tripleTotal_model` from
`lean/SSA/Conc/Closed.lean` to the actual denotation of a closed SSA region
on the full ghost machine. It uses the top-level empty obligation set,
empty initial tokens and the return assertion `obs(⊤, ∅) ∗ Q`.
It assumes equivariance, no invention, W1/W2, local actions, valid
specifications, inhabited formulas, a satisfying initial split and a
derivation excluding the two equality-to-effect rules. No fairness or
nonblocking effect is required.

## Pools with parts

[The open API](../../../Silmaril/SSA/DeadlockOutcomes/Open/Thms.lean)
extends `notes/concurrent/model.md` §5.10 and
`lean/SSA/Thread/PoolEnv.lean`, `PoolClosed2.lean` through
`PoolClosed6.lean`, `PoolAdequacy.lean` and `PoolLawAcquire.lean`.

`BlockedAt` records an environment endpoint reached by a finite
`Pool.sys` run at which the pool fits. Either all remaining threads wait
on held locks or running joins, or a thread has an empty action at the
whole world. The first case requires a nonempty pool and excludes even
a local retirement step (`allWaiting_no_step`). The environment could
still unblock it. This observation tests what happens if the environment
stays at that endpoint. It makes no prediction about its future moves.

- `blocked_closed_iff` extends P5 to blocking beside `Pool.Env.still`.
  It requires equivariance, safety with no main stop, a fitting initial
  pool and knowledge of the main id and all run-token ids. Fresh steps
  can be renamed, and finished threads can retire before the waiting test.
- `MayLe` and `PartialLe` keep the original safety and four observation
  clauses. They compare `BlockedAt` in opposite directions over the
  original named-environment tests. They induce the same equivalence.
  `mayLe_closed` and `partialLe_closed` extend D13 at token-free parts
  under W1, equivariance, no invention and the stated support hypotheses.
  `mayLe_total` transports a framed total triple.
- `acquire_acquire` retains the original safety premises and requires that
  neither side can block in **any** of the quantified tests. A single
  successful run cannot establish this condition.
- `total_still` starts from `SafeDTot True` with a level map, an empty
  lockset at the top level, a finitely supported return postcondition
  requiring discharged obligations, and a compatible frame. Under W1,
  equivariance and no invention, **every** finite prefix beside the
  stationary frame admits an `Ends` with a main result and admits
  neither `BlockedAt` nor `DivAt`.

The open transition system still carries the original parts. The total
result uses level and obligation information from the initial safety
proof. It does not introduce a calculus of obligations for moving
environments, or prove replacement, loop congruence or a monad quotient
for the strengthened orders.

## Fair scheduling

[The fair API](../../../Silmaril/SSA/DeadlockOutcomes/Fair/Thms.lean)
uses the existing [fair pool handler](ssa-fair-pools.md).
`fairBlocked_iff` includes the last selection for an empty action. Both
deadline policies preserve all finite deadlocks. `legacy_fair` recovers
`runFair`. Under equivariance `fair_eq` filters only divergence, retaining
it for reachable bottom or a fair infinite path. `fair_locks` gives the
same two rows under either policy.

## Build

From the repository root, these targets include the core and lock headers
and all proofs in the extension.

```sh
lake --wfail build +Silmaril.SSA.DeadlockOutcomes.Open.Thms +Silmaril.SSA.DeadlockOutcomes.Fair.Thms
make check-source
```
