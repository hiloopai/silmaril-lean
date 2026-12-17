# Can the run equation preserve effects at external cuts?

**No.** Two partially typed regions are equal under all five standard SC
pool observations. Only one passes the nonblocking generator check at
external nodes. A child can wait for a shared lock while its parent diverges.
A pool with a thread at bottom cannot exhibit joint deadlock.

The [§7 typing rules](run-effect-judgments.md) use joint deadlock and
return tags. Their effect-transfer theorem also covers immediate join.

[Neel Krishnaswami][credit] designed *ssa-v2* and proved the typing, pool
and choice laws used here. His `notes/concurrent/theorems.md` T4 and
`notes/concurrent/hiding.md` §§1.1, 1.3 and (N1) leave this question open at
`4173ea21042244647d00d42c434f76529d35dc65`. The fork example and transfer
proofs here are independent. They use the [revised standard equation](../krishnaswami-run-order.md)
and the [two pool orders](../krishnaswami-pool-orders.md).
Krishnaswami’s subsequent decision 71 in `notes/lab-assertions-fork.md`
at `82249052880d07eb4691bd2e97a2c4e9e61f5a89` selects the reading on runs.
The positive result below applies to its nonblocking clause.

## The separating run

Both regions start at Krishnaswami’s `n1Pre` with a plain half share of
lock ℓ and `obs(1, ∅)`. The precise level-zero lock invariant guards
a heap cell. The fork gives the child the share with the level-one
obligation. The parent retains the handle. Each loop is a silent back edge.

| Region | Parent | Child |
| --- | --- | --- |
| `waiting` | Loop | Acquire ℓ, release ℓ, loop |
| `quiet` | Loop | Loop |
| `mixed` | The standard flip selects `waiting` or `quiet` before the fork. | As selected |

1. [`leR_fork_acquire_release`][fork] uses Krishnaswami’s four-clause
   acquire/release refinement and fork congruence. Before the fork a
   safe thread can step. Afterwards the parent stays at bottom. Thus the
   lower side never shows the fifth observation, for **any** eligible
   table, frame or named observer. This works for any safe child
   continuation and any share.
2. [`waiting_le_quiet` and `mixed_eq_quiet`][example] give
   `waiting ≤ quiet` and hence `mixed = quiet`. Both sides have
   derivations without either effect cast. `quiet` has the ordinary
   nonblocking effect and reaches no external cut.
3. [`mixed_waits`][witness] takes the left reply, then a fresh fork.
   The stationary environment holds the other half. The reached pool
   fits, the child waits at an external acquire, and the acquire
   generator fails even `nb`. The input exists at every valuation.

For the **lone** half-lock acquire, [`n1_not_leR`][n1] already rules out
the original (N1) equation. Whole-lock acquire/release is internal.
Neither earlier example separates external cuts under the revised equation.

## Which effect transfers?

[`Inside`][defs] starts with the pool, its run tokens and the outbox.
A whole lock share assembled from these holdings admits the free contents.
A handle admits the stopped thread’s part. The construction repeats.
A token outside that closure makes the corresponding name external.
`AllCuts` inspects **reached** roots, including disabled ones, in the
same named experiments as the fifth clause. `Generators` applies the
released `thrGen` test there. External roots are shared acquire/release,
external join and stop with an outside handle.

The notes give a generator requirement without specifying a new segment
semantics between external nodes. [`separates`][witness] covers **any**
reading that accepts ordinary typed `nb` and requires that generator
test. The counterexample concerns semantic equality in partial mode.
It makes no claim of a derivation of the equation, a total typing,
or failure of T4 for the stronger thread relation.

| Result | Sufficient hypotheses |
| --- | --- |
| [`neverStuck_of_piSafe`][transfer], [`nb_of_effect`][region] | Safety and ordinary segment `nb` imply the cut check. To also exclude every joint deadlock, require I0, which rules out empty successful base outcome sets. The standard machine satisfies it. |
| [`nb_of_refines`, `nb_iff`][region] | Absence of joint deadlock passes down the run order and both ways under the standard equation. The fifth clause alone suffices. |
| [`generators_of_exposes`][transfer], [`cuts_of_refines`][region] | If the upper side avoids joint deadlock, require every lower external acquire or join to be reachable with **all** live threads waiting, possibly in another fitting test at the same input. A named observer can halt there. |
| [`generators_of_leR`][transfer] | To start with the upper cut check alone, also require an external waiter in every reachable nonempty upper pool where all threads wait. Run validity supplies fault freedom. No I0 premise is needed here. |

See the [two test conditions][tests]. A lone half-lock acquire admits
a joint test for every continuation. [`mixed_run_nb`][witness] proves
that `mixed` avoids joint deadlock and fails the exposure condition.
The older [`NbU`][unit] asks for *some* exit or divergence at each
covered observer state. [`Avoids.nbU`][avoids] gives it from absence
of joint deadlock.

## Public client

```lean
module
import Silmaril.SSA.Refinement.ExternalCuts.Thms

open SSA SSA.ExternalCuts SSA.ExternalCuts.HalfLock
open SSA.Designated.SC SSA.Designated.SC.Std

example : CEqReg (SSA.RunOrder.SC.Std.poolEq ℕ) n1Ty mixed quiet n1Pre ∧
    RegionNb (mixed (𝔸 := ℕ)) n1Pre ∧ ¬ RegionCuts .nb (mixed (𝔸 := ℕ)) n1Pre :=
  ⟨mixed_eq_quiet, mixed_run_nb.1, mixed_not_effect _⟩

#print axioms SSA.ExternalCuts.HalfLock.counterexample
#print axioms SSA.ExternalCuts.neverStuck_of_piSafe
#print axioms SSA.ExternalCuts.generators_of_leR
```

The [client file][client] also uses distinct names and applies the transfer
criterion to a typed comparison. From the repository root run

```sh
m=Silmaril.SSA.Refinement.ExternalCuts.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/refinement/ExternalCuts.lean
lake env leanchecker --fresh "$m"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/Refinement/ExternalCuts/Defs.lean
[fork]: ../../../../Silmaril/SSA/Refinement/ExternalCuts/Fork/Thms.lean
[example]: ../../../../Silmaril/SSA/Refinement/ExternalCuts/Example/Thms.lean
[witness]: ../../../../Silmaril/SSA/Refinement/ExternalCuts/Witness/Thms.lean
[transfer]: ../../../../Silmaril/SSA/Refinement/ExternalCuts/Transfer/Thms.lean
[tests]: ../../../../Silmaril/SSA/Refinement/ExternalCuts/Transfer/Defs.lean
[region]: ../../../../Silmaril/SSA/Refinement/ExternalCuts/Region/Thms.lean
[n1]: ../../../../Silmaril/SSA/KrishnaswamiRunOrder/Std/Stuck/Thms.lean
[unit]: ../../../../Silmaril/SSA/Krishnaswami9BA/Thread/UnitPred/Defs.lean
[avoids]: ../../../../Silmaril/SSA/Refinement/NoFault/Rigidity/Thms.lean
[client]: ../../../../tests/ssa/refinement/ExternalCuts.lean
