# Closed pools in Neel Krishnaswami’s concurrent SSA

**Neel Krishnaswami** wrote the calculus, machines, scheduler, safety
relations and original proofs in *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. Silmaril publishes the
[port](ssa-krishnaswami.md) with his permission. See the
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[third-party references](ssa-krishnaswami.md#sources-cited-by-the-development).

**In the standard heap model, a closed program typed with `nb` can block
exactly when it can reach a ghost inhale with no resource compatible with
the current heap.** It cannot get stuck waiting for a lock or a join.
A two-step counterexample refutes the stronger proposal in
`notes/concurrent/lean.md` §7 item 7(c)(xi) in partial mode. The original
T1′ total-correctness guarantee holds for every effect.

These are new Silmaril results. The source rules, including effect transfer
by equality, remain unchanged. The proofs below are in
`SSA.ClosedPoolSafety`. For example,

```lean
module

public import Silmaril.SSA.ClosedPoolSafety.Standard.Thms

#check SSA.ClosedPoolSafety.standard_blocked_iff
#check SSA.ClosedPoolSafety.standard_total_progress
```

## Which guarantee applies?

`closedPool r` starts the main thread with an empty environment, erases
the formula annotations from its denotation and uses the original pool
`St.init`. The initial owned heap `h` has no tokens, with observation
`obs(⊤, ∅)`, and must satisfy the precondition. The results quantify over
every compatible frame `g` with `Join h g w`. They concern executions in
the full ghost machine `I.M`, including the actual pool transitions.

| Hypotheses in the standard model | Result in [Standard.Thms](../../../Silmaril/SSA/ClosedPoolSafety/Standard/Thms.lean) |
| --- | --- |
| All rules, original effects | `standard_valid` proves T1 for regions and labels. `standard_triple` and `standard_tripleTotal` give T1′ with the exit postcondition and frame. The total triple uses the stoup condition below. |
| Either mode, `nb`, all rules | `standard_enabled` proves every unfinished thread is enabled. `standard_stuck_iff` identifies the obstruction at each reachable configuration. `standard_blocked_iff` characterizes existence of a blocked run. |
| Either mode, `nb`, every inhale offers a compatible resource in every heap | `standard_nonblocking` excludes reachable faults and stuck configurations. `Acts availableAction` checks the whole denotation. It is sufficient and can be stronger than checking reachable heaps. |
| Either mode, `nb`, neither effect-transfer rule used | `standard_progress` excludes faults and stuck configurations. At every reachable state the pool is done, some thread is at bottom, or there is a concrete pool step. |
| Total mode, stoup postcondition `obs(⊤, ∅) ∗ Q` | `standard_total_progress` excludes faults, stuck states and divergence. Every finite prefix ends in a configuration that is done or can step, and extends to a finite pool exit. No `nb` or inhale test is required. |

`PoolStuck` counts both a non-final pool with no enabled thread and a
thread at a base action with an empty outcome set. The second case counts
even if another thread can step. `step_empty_iff` reduces it to failure
of `hasResources`. A fault has a separate representation. Bottom denotes
divergence, which partial mode allows. The results impose no fairness
assumption.

## Why the extra nonblocking claim fails

The original `Machine.psiNb` asks, at each environment state covered by
some run, for **some** run that exits there or diverges there. The witness
may take different program choices. `mayBlock_counterexample` and
`mayBlock_pool` exhibit this difference for a tree that chooses between
return and an impossible inhale.

[Conflict.Thms](../../../Silmaril/SSA/ClosedPoolSafety/Conflict/Thms.lean)
also proves the counterexample at the level of **typed terms**.

1. `Conflict.program` chooses a fresh name `l`, leaving the heap unchanged.
2. An optional inhale offers either the empty resource or the cell `l ↦ 0`.
   Choose the cell.
3. The next inhale requires that same cell. Heap composition requires disjoint
   domains, so this thread has no outcome.

`conflict_typed` derives the partial judgement with `Fx.one`, which has
`nb`. The equations `inhaleInhale`, `inhaleExhale` and
`newInhaleExhale` equate the program with return. `eqEffectReg` transfers
its effect. `conflict_initial` inhabits the precondition.
`conflict_two_steps` constructs both steps for any initial heap.
`conflict_on_empty` specializes scheduler blocking to natural-number names
and the empty heap. This leaves the separate T5 question of a nonempty
outcome set open here.

## Proof and source map

The labels refer to `notes/concurrent/theorems.md`, with arguments in
`proofs-safety.md` and `proofs-laws.md` in the same directory. For each
original module below insert its name into
`Silmaril.SSA.Krishnaswami.<module>.Thms`. The original namespaces are
rooted at `SSA`.

| Source | Krishnaswami’s results used | Silmaril extension |
| --- | --- | --- |
| K1 | `Thread.Tok`, `Thread.Obs` and the finite-map and product separation algebras | Reuse the token and support laws. |
| K2 | `Thread.Pool` relates exits, faults, blocking and divergence to `run`. | `progress`, `pool_exit`, `total_progress` extract steps and finite exits. |
| K3(a–e) | `Thread.SafeLaws`, `Thread.SafeDLaws`, `Thread.SafeDTotLaws` | Reuse the structural rules. |
| K3(f–i) | `Thread.Embed`, `Thread.SafeDTotLaws`, `Thread.SafeDNames`, `Thread.SafeDTotNames` | [ThreadSafety.Thms](../../../Silmaril/SSA/ClosedPoolSafety/ThreadSafety/Thms.lean) covers arbitrary total base trees and erased thread trees. See the support condition below. |
| K4 | `Thread.SafeLaws`, `Conc.Thread`, `Conc.ThreadTot`, `Conc.EffThread` | Reuse the seven node and term rules. |
| K5 | `Thread.World` proves step and run safety. | `pool_enabled` and `pool_nonblocking` preserve the effect invariant across forks and fresh-name choices. |
| K6–K8 | `Thread.Total` proves `GoodAt.waits`, `GoodAt.enabled_nonempty` and `GoodPool.run_total`. | `total_progress` applies at arbitrary reachable pools. |
| T1, T1′ | `Conc.Sound`, `Conc.Closed`, `Std.EqTEqEff` | `standard_valid` uses `Std.sat_teqEq_inner` and `Std.keepsEff_teqEq` from the pin. These discharge the equality premises for the original predicates. |

### The alternative segment predicate

[Segments.Thms](../../../Silmaril/SSA/ClosedPoolSafety/Segments/Thms.lean)
introduces `mustNb`. At every reachable node on the owned part it excludes
a fault there and blocking in **any** compatible frame. `mustNb_step`
preserves the invariant when the frame changes. `mustNb_laws` and
`mustNb_names` supply the segment laws. `mustNb_psiNb` proves implication
to the original predicate on finitely supported trees.

The [generic theorems](../../../Silmaril/SSA/ClosedPoolSafety/Thms.lean)
use Krishnaswami’s `PiSafe`, `Stages` and induction on derivations.
`allRuns` keeps the original read-only and determinism predicates.
`generators` uses equivariance, no invention of names, W1, local base
actions and valid specifications. `valid_allRuns` and `typed_nonblocking`
also use W2. The closed-pool theorem needs a nonempty formula type. It excludes
`eqEffectReg` and `eqEffectLab`. The version `typed_nonblocking_of_eq`
requires an equality satisfying the inner equations and preserving the
stronger effects. `no_allRuns_equality` proves these two premises jointly
impossible for the standard model. The enabled-thread result
`effect_enabled` works with either interpretation.

### Total embedding and hidden names

For K3(f), `triple_embed_total` lifts a total triple of local actions with
supported tree and postcondition. `embed_total` uses persistent actions,
stepwise safety, `mustNb` and absence of divergence on the owned part.
Both use W1 and preserve the tokens and lockset. `total_to_partial`
changes both the least fixed point and the mode flag.

For K3(h,i), `partial_smul` and `total_smul` transport safety when the
machine and formula meaning are equivariant and the level is invariant.
`partial_names` and `total_names` track names at both exits.
`partial_forget_names` and `total_forget_names` can shrink knowledge
from `D ∪ s` to `D` if `supp φ ∩ s ⊆ D` for every formula `φ`.
They require W1 and the same equivariance premises. `D` must contain
the names of the owned part and support the tree and both postconditions.
The postconditions must be independent of the known names.

Krishnaswami identified the formula-choice problem in `lean.md` §5.
`bareLock_counterexample` proves that unrestricted forgetting fails on
erased trees. The lock node has empty support. Take formulas to be names,
all denoting the empty resource. Knowing one name suffices to choose a
formula, but knowing none makes the node unsafe. The pin’s results for
trees carrying explicit formulas are unaffected.

## Examples and checks

[Examples.Thms](../../../Silmaril/SSA/ClosedPoolSafety/Examples/Thms.lean)
proves `prog1_exit` (Krishnaswami’s join program returns 1) and `prog2_exit`
(a finite exit for his shared-lock program). `forkDetach_runs` adapts the
first program so the child frees the transferred cell and the parent
detaches. `inhaleName_runs` checks effect transfer for an inhale offering
the empty resource.

With Elan and the repository’s pinned dependencies, run these commands
in Bash. The replay checks every extension module on top of its imports.

```bash
git clone https://github.com/hiloopai/silmaril-lean.git
cd silmaril-lean
targets=(+Silmaril.SSA.ClosedPoolSafety.{Examples,Conflict,ThreadSafety}.Thms)
make check CHECK_TARGETS="${targets[*]}"
find Silmaril/{,Proofs/}SSA/ClosedPoolSafety -name '*.lean' |
  sed 's/\.lean$//;s,/,.,g' |
  lake env bash -ec 'while read -r m; do
    SILMARIL_REPLAY_MODULE="$m" lean tools/compiler-explorer/Replay.lean
  done'
```

The [port audit](../../../tests/ssa/krishnaswami/Audit.lean) describes how to
follow types and bodies at private import visibility. For a single public
result use `#print axioms SSA.ClosedPoolSafety.standard_blocked_iff` with
the import above.
