# Executability and ghost erasure in concurrent SSA

**Neel Krishnaswami** designed the calculus and proved the underlying machine
and pool theory in *ssa-v2*. See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for permission and provenance. The library at
`80df7eaef18731316a51ccf036a32b6eb662b033` is unchanged.
Decision 45 in `notes/concurrent/ghost.md` at
`28edfc9acf0684441d624c08194b6a8cd73782f1` distinguishes observations from
specification actions. The implementations, counterexample and proofs here are
new Silmaril work in namespace `SSA.ExecGhost`.

## S12 for typed λ_lab with threads

Use [`executable_derivation`](../../../Silmaril/SSA/ExecGhost/Regions/Thms.lean)
for a pinned `Ref.CTm` region. It compares the original program in the
resource pool with the result of a syntax traversal in the physical
scheduler. It proves all four components of
[`Corresponds`](../../../Silmaril/SSA/ExecGhost/Closed/Defs.lean).
This covers arbitrary label recursion, fork, join, detach and all four
lock formers. Start with `import Silmaril.SSA.ExecGhost.Thms`.

1. Choose a [`Scope Γ Δ`](../../../Silmaril/SSA/ExecGhost/Syntax/Defs.lean).
   `Γ` is the full context and `Δ` its computational subsequence.
   Use `.all Γ` when all inputs are computational. An internal observation
   always extends just the full context. The other binders extend both.
   `Separated r s` requires each computational operand to be a renaming
   of a pure term in the smaller context. Predicates and formulas use
   the full context. Inhale, exhale and ghost name creation are excluded.
2. `eraseScoped r s` implements the check using Krishnaswami's
   `Tm.pren` from `lean/SSA/Lab/Strengthen.lean`. `erase_defined` proves
   success **iff** separation. `erase r s ok` is total on that domain.
   It reuses `CTm` with singleton slots for fork and lock formulas.
   `erase_real` excludes all ghost formers in the output.
   `erasedTree` projects the environment and forgets the singleton slots
   before running. `erasedTree_eq` makes independence of ghost inputs explicit.
3. `Admits (executable I allow) True r` tests every action generator,
   including in the child and unselected branches. It excludes the kind
   of `I.sched.ch` and any further kinds rejected by `allow`.
   `erase_exec` proves preservation for **any** action predicate.
   This is a conservative syntactic effect check alongside the pinned
   effect judgement. It makes no assumption about what an arbitrary
   `CEffAlg` records. The old effect alone need not certify this test.
4. Supply a partial `CDerOn` derivation, a satisfied precondition and a
   fitting initial whole and frame. The known names must cover the
   environment, part, main id and run-token ids. Krishnaswami's
   `CDerOn.valid_std` also requires equivariance, no invention of names,
   the two nominal separation laws W1 and W2, locality, valid action
   specifications and exclusion of `eqEffectReg` and `eqEffectLab`.
   Use `executable_region` from `CValidReg` to avoid those additional
   syntactic soundness premises. Both use the pinned `I.Mt`, whose
   observation test includes global functionality.

[`term_uniform`](../../../Silmaril/SSA/ExecGhost/Denotation/Thms.lean)
proves the stronger induction hypothesis needed at an observation.
For fixed computational inputs and label argument one bound works
for **all** hidden environments until the next productive head.
`uniform_bind` and `uniform_dagger` preserve it. `projects_label`,
`projects_region` and `region_link` derive structural projection.
Support follows from `CTm.supports_den` in `lean/SSA/Conc/Term.lean`,
even for empty observation sorts. Safety implies validity of observations.

For potentially unsafe visible actions use `executable_scheduler` with
validity of reachable observations. This compares actual faults as well
as the other three observations. `executable_heads` rules out all ghost
and disallowed actions at every reachable erased head. The source and
target share an ambient action signature. No equality of fair traces or
open-system contextual equivalence is claimed.

## Choice and read-only effects

[Choice](../../../Silmaril/SSA/ExecGhost/Choice/Thms.lean) extends any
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

[Runs](../../../Silmaril/SSA/ExecGhost/Runs/Thms.lean) gives a precise reading of
S12 (`notes/concurrent/theorems.md`) on the pinned `SSA.St` and
`Machine.PoolStep`, as defined in `lean/SSA/Thread/State.lean` and
`lean/SSA/Thread/Pool.lean`. There is no change to the scheduler.

* [Trees](../../../Silmaril/SSA/ExecGhost/Trees/Defs.lean) defines a structural
  relation on possibly infinite trees. `Erases p t u` permits a finite prefix
  of observations on the left. All their possible results give the same
  erased tree. At a visible node both sides have the identical action and
  argument. Every pair of corresponding continuations must again be related.
  This includes the parent and the child of fork. Bottom and results match.
  Only runnable actions and the thread and lock nodes can be visible.
* [Pools](../../../Silmaril/SSA/ExecGhost/Pools/Thms.lean) lifts this relation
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
local prefix bound can change after each visible step. The more general
projection below treats unbounded silent recursion. The result compares may-observations
of closed pools, without external environment moves or timing observations.

Build with `lake build --wfail +Silmaril.SSA.ExecGhost.Runs.Thms`.

## Variables, effects and preconditions

The distinction between computational and ghost variables follows
Jad Elkhaleq Ghalayini and Neel Krishnaswami,
[*Explicit Refinement Types*](https://doi.org/10.1145/3607837), ICFP 2023.

[Code](../../../Silmaril/SSA/ExecGhost/Code/Defs.lean) presents regions as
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

[Observation](../../../Silmaril/SSA/ExecGhost/Observation/Thms.lean) connects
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

## Closed programs with tokens

For guarded graphs use
[`typed_erasure`](../../../Silmaril/SSA/ExecGhost/Closed/Thms.lean).
For an executable graph over an equivariant base machine, supply the pinned
`Machine.SafeD` at the initial part, with no main-thread stop postcondition,
and `Pool.FitsAt` at the initial whole and frame. The known names include
the main id and the run-token ids. The theorem assumes inhabited observation
sorts. It derives nominal support, observation validity and termination of
consecutive observation prefixes. `typed_graph_runs` instead accepts finite
support of the target and allows empty sorts. `local_graph_runs` uses
`withGhost` and the local witness premise.

[Corresponds](../../../Silmaril/SSA/ExecGhost/Closed/Defs.lean) compares
the original annotated tree in `Pool.Cfg.closed` with the erased tree in
`St.init`. The four observations have the following meanings.

* Exit iff a `Pool.RunG` empties the pool, places the result in the
  main outbox and fits the final physical state with some residual tokens.
  Only the value, physical state and private-name restriction are reported.
* Fault iff a token run reaches `Pool.Fault`. Both are impossible for a
  safe fitting source. The separate `same_runs` theorem compares actual
  faults even without visible-action safety.
* Blocking iff a token run reaches `TokenStuck`. The new
  [table test](../../../Silmaril/SSA/ExecGhost/Parts/Defs.lean) admits either
  an action with no outcome or an unfinished pool with every thread
  disabled. `settle` first lets returns and stops deposit their resources
  and consumes the corresponding run tokens. Then a join waits exactly
  for a handle still running, and an acquire waits exactly for a held lock.
* Divergence iff `Pool.DivG`, including bottom and infinite executions.

Krishnaswami's `lean/SSA/Thread/PoolClosed{2,3,4,5}.lean` supplies P5
for exits and divergence and the correspondence `Pool.Rel`. The new
[`token_block_iff` and `no_scheduler_fault`](../../../Silmaril/SSA/ExecGhost/Parts/Thms.lean)
use the table agreement with handles and fractional lock cells.
`erase_token_path` and `restore_token_path` also relate unfinished
finite paths in both directions up to fresh names.
[`erases_unique` and `erases_supports`](../../../Silmaril/SSA/ExecGhost/Support/Thms.lean)
explain the role of inhabited sorts.

For the [pinned region bridge](../../../Silmaril/SSA/ExecGhost/Regions/Thms.lean),
`region_erasure` uses `CValidReg`. `derivation_erasure` takes an actual
partial `CDerOn` derivation and the hypotheses of `CDerOn.valid_std`,
including the two excluded effect-equality rules. Supply a state satisfying
the precondition and a structural erasure of that region's denotation.
The older syntax can read an observed value in a computation. Consequently
the old judgement alone does not establish the new separation discipline.

## Unguarded iteration and silent divergence

[Iteration](../../../Silmaril/SSA/ExecGhost/Iteration/Thms.lean) allows
an observing thread to loop forever. `Projects` extends `Erases`.
A productive target head still requires a bounded prefix leading to
that head for **every** observation result. When the target is bottom,
`Stage.spin` also permits another observation with all continuations
projecting to bottom. In particular a silent loop cannot justify an
arbitrary result on an inhabited sort.

* `projects_bind` and `projects_dagger` are compositional, including
  for Krishnaswami's least fixed point in `lean/SSA/Tree/Dagger.lean`.
  In the productive case use the finite sequence of immediate redirects
  on the erased side. For bottom use the source sequence instead, up
  to its first actual observation, or match bottom directly.
  `projects_unique` and `projects_supports` need inhabited observation
  sorts. The compositionality and run theorems do not.
* `catch_up` runs the observations of threads with productive targets.
  It leaves a possible spin alone so that a different thread can still
  act. `project_silent` decreases the sum of delays or witnesses an
  erased thread at bottom. `lift_bottom` either finds source bottom or
  supplies another actual step. Thus the divergence proof works in
  both directions, even in the presence of competing threads.
* `project_runs`, `projected_runnable`, `closed_projection`,
  `project_token_path` and `recover_token_path` have the same machine,
  observation and ownership premises as their finite-prefix versions.
  Their structural premise is `Projects`. This result introduces no
  fairness condition and does not equate the lengths of executions.

## Why the hypotheses matter

[Witnesses](../../../Silmaril/SSA/ExecGhost/Witnesses/Thms.lean) gives
three closed regions in the pinned syntax.

* `leak_rejected` tries to jump with the value just observed.
  Strengthening fails even when that value has a computational data type.
* `invalid_observation_counterexample` observes unit at the false
  predicate and then returns unit. Separation and the action test pass.
  The original scheduler faults and the erased scheduler cannot fault.
  Thus reachable observation validity or a sufficient typing premise
  is essential.
* `observeLoop` observes unit at the empty resource and jumps back.
  `loop_safe` proves partial safety for every postcondition.
  `loop_diverges` shows divergence in the resource pool with empty
  initial tokens on any whole of an equivariant model. `loop_bottom`
  identifies the erased tail call with bottom, and `loop_unbounded`
  rules out every finite-prefix erasure of this source.

## Checking the whole extension

```sh
lake build --wfail +Silmaril.SSA.ExecGhost.Thms
make check CHECK_TARGETS=+Silmaril.SSA.ExecGhost.Thms
lake env leanchecker --fresh Silmaril.SSA.ExecGhost.Thms
```
