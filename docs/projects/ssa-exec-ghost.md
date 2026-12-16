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

## Variables, effects and preconditions

The distinction between computational and ghost variables follows
Jad Elkhaleq Ghalayini and Neel Krishnaswami,
[*Explicit Refinement Types*](https://doi.org/10.1145/3607837), ICFP 2023.

[Code](../../Silmaril/SSA/ExecGhost/Code/Defs.lean) presents regions as
guarded graphs. A label and its computational arguments form `C`.
The graph selects its next block from `C` alone. All pure tests, ordinary
arguments, lock and thread names, returned values and successor labels are
therefore independent of the logical environment. The block can consult
that environment in an observation predicate, a fork pre/post pair, a lock
invariant and the logical environment passed to a successor. An observation
extends the logical environment with a value of any of the signature's
observation sorts, even a computational data type.

`Graph.erase` is total. Its output type has no formula or logical
environment. `erase_effect` proves that it removes exactly the observation
generator. `erase_attributes` proves the resulting code is real and has
the same executability. Effects here are sets of generators, unioned over
all labels, including unreachable ones. `flip_attributes`,
`observe_attributes` and `thread_attributes` distinguish the two tests.

`graph_erases` derives structural erasure at every environment by unfolding
Krishnaswami's `Tree.dagger` on both graphs. The graph may recurse and fork
without a global bound. Each back edge follows an action or thread node.
`graph_runs` needs finite support of the initial trees, an equivariant
machine and valid observations. The raw and annotated trees share an
ambient signature. Only the raw tree runs after erasure and
`erased_runnable` proves which actions it can reach.

[Observation](../../Silmaril/SSA/ExecGhost/Observation/Thms.lean) connects
decision 41 to `lean/SSA/Ghost/Step.lean` and `lean/SSA/Par/GhostOnly.lean`.
`Determines P w e` requires a witness on some subpart and uniqueness among
all splits of **this** whole. `determines_supp` rules out a private name
by permuting the splits. `observe_step` identifies the singleton outcome
in `withGhost`. For a fixed witness across frames `observe_agrees` gives
agreement with return and `observe_readonly` gives the concurrent effect.
`valid_of_determines` checks the premise only at reachable observations.
On the pinned `withGhostT` machine, which checks global functionality,
`valid_of_no_fault` derives validity from absence of reachable faults.

The graph interface is a semantic language with separate environments.
It does not change `Ref.CTm`, `CDerOn` or the pinned effect algebra.
It does not translate arbitrary unguarded label recursion. Decision 44
defers havoc and replacement. Neither is a constructor here.

Build with `lake build --wfail +Silmaril.SSA.ExecGhost.Code.Thms`.
