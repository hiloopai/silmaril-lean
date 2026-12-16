# Executability and ghost erasure in concurrent SSA

**Neel Krishnaswami** designed the calculus and proved the underlying machine
and pool theory in *ssa-v2*. See the [notice](../../NOTICES/KrishnaswamiSSA/README.md)
for permission and provenance. The library at
`80df7eaef18731316a51ccf036a32b6eb662b033` is unchanged.
Decision 45 in `notes/concurrent/ghost.md` at
`28edfc9acf0684441d624c08194b6a8cd73782f1` distinguishes observations from
specification actions. The implementations, counterexample and proofs here are
new Silmaril work in namespace `SSA.ExecGhost`.

## Choice and read-only effects

[Choice](../../Silmaril/SSA/ExecGhost/Choice/Thms.lean) extends any
`SSA.ActSig` and `SSA.Machine` by an ordinary action `flip : 1 → 1 + 1`.
`runnable` excludes its kind. `flip_step` characterizes every representative
of every step, including the empty set of private names and unchanged state.

* `duplicate_counterexample` distinguishes two calls returning a pair from
  one call returning its result twice. The pair of opposite injections can
  occur only in the first program.
* Use the second reading proposed in decision 45. Exclude flip from `ro`.
  In `lean/SSA/Run/Behave.lean`, `Machine.Ro.det` already gives determinism.
  `flip_not_det` and `flip_not_ro` require a nonempty precondition.
  `flip_not_psiRo` refutes the concurrent reading in
  `lean/SSA/Thread/PsiRo.lean` at every part and name set for an equivariant
  base machine. Agreement with bottom forbids exits. Agreement with one
  return forces the two injections to coincide.
* `shows_choose` gives the union of the two branches for exits, faults,
  blocking and divergence. `flip_discard`, `flip_swap` and `flip_assoc`
  follow for finitely supported branches, in every starting state.
  These are sequential may-observations. They do not assert open-pool
  contextual equivalence or a new rule of the pinned calculus.

Build with `lake build --wfail +Silmaril.SSA.ExecGhost.Choice.Thms`.

## Erasure on the scheduler

[Runs](../../Silmaril/SSA/ExecGhost/Runs/Thms.lean) gives a precise reading of
S12 (`notes/concurrent/theorems.md`) on the pinned `SSA.St` and
`Machine.PoolStep`, as defined in `lean/SSA/Thread/State.lean` and
`lean/SSA/Thread/Pool.lean`. There is no change to the scheduler.

* [Trees](../../Silmaril/SSA/ExecGhost/Trees/Defs.lean) defines a structural
  relation on possibly infinite trees. `Erases p t u` permits a finite prefix
  of observations on the left. All their possible results give the same
  erased tree. At a visible node both sides have the identical action and
  argument. Every pair of corresponding continuations must again be related.
  This includes the parent and the child of fork. Bottom and results match.
  Only runnable actions and the thread and lock nodes can be visible.
* [Pools](../../Silmaril/SSA/ExecGhost/Pools/Thms.lean) lifts this relation
  to a finite pool. `Link` requires identical thread ids, modes and lock
  tables. `Valid` asks only that each reachable observation has one outcome
  with unchanged state and no new name. `erase_step` matches a visible
  step with names fresh on both sides or identifies a `Silent` observation.
  `erase_silent` strictly decreases the sum of prefix depths. `normalize`
  and `lift_aligned` give the converse, including the case where a join
  must first let a child finish observing.
* For an equivariant machine, `erase_reaches` and `lift_reaches` match
  reachable endpoints up to a permutation. `erased_runnable` excludes
  specification and ghost nodes throughout the erased run. `same_runs`
  identifies all scheduler exit outcomes (value and final state modulo
  private names), possible faults, blocking and divergence. It allows
  visible actions that fault or have no outcome, illegal lock operations,
  deadlocks, a thread at bottom and infinitely many visible steps.
  The proof uses Krishnaswami's fresh-name argument in
  `lean/SSA/Thread/PoolClosed2.lean`.

There is no fairness assumption or equality of schedule lengths. The
local prefix bound can change after each visible step. Unbounded silent
recursion needs separate treatment. An infinite sequence of observations
cannot simply be replaced by a return. The result compares may-observations
of closed pools, without external environment moves or timing observations.

Build with `lake build --wfail +Silmaril.SSA.ExecGhost.Runs.Thms`.
