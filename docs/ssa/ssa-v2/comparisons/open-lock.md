# G4 · Lock ownership and deadlock in open pools

**Neel Krishnaswami** proved both G4 refutations in *ssa-v2* at
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See
`notes/concurrent/refinement.md` §§4.1, 4.3, 4.9 and 4.11,
the [public release][bridge] and the [attribution notice][notice].
Both tests separate the programs at the **same initial environment endpoint**.
The [correspondence](#correspondence) relates his tests to Silmaril's.
The [share classification](#which-shares-restore-the-equations) gives the
exact conditions for the equations on the standard G4 parts.

## Krishnaswami’s proofs and their scope

| File under `lean/SSA/SC/` | Public declaration and premises |
|---|---|
| [`Thread/PoolStuck.lean`][upobs] | `Pool.ShowsStuckS` quantifies inclusion of `Pool.StuckAt` over the named, fitting singleton starts, with compatible stop posts. |
| [`Thread/PoolStuckLaw.lean`][uplaw] | `Pool.not_showsStuckS_acquire_acquire` allows **different** precise formulas on distinct locks. Only the first must contain `emp`. `Pool.not_showsStuckS_acquire_release` needs precision alone. Both use an empty stop post. |
| [`Std/Stuck.lean`][upstd] | `Std.not_showsStuckS_acquire_acquire_std` fixes the first formula to `emp`. `Std.n1_not_showsStuckS` finds a part of the precondition for the waiting arm versus return, for every valuation and initial set of known names. |

These three Lean files and `notes/concurrent/refinement.md` have identical
Git blobs at `6e048a653d77c3682827cb4f9676d39c2986063a`.

## Independent results in Silmaril

The following proofs were developed from Krishnaswami’s notes at
`a2ebf544f396e3308a97fe978015623e04822480`. They use the public
`lean/SSA/SC/Std/UnitPred.lean` regions for N1.

| Source claim | Result in [`SSA.Refinement.OpenLock.Standard`][standard] |
|---|---|
| G4, acquire ℓ then m versus m then ℓ, both exiting with unit | `two_locks` separates the denotations of `forward` and `backward` when ℓ ≠ m. `two_orders` proves four-clause equivalence and refutes **both** five-clause directions at the same local part. |
| G4, acquire and release ℓ then exit versus exit | `resource_sat` witnesses the original N1 precondition. `n1_test` proves possible deadlock on the left and an end with the same part and no possible deadlock on the right. `n1_orders` shows the loss of the four-clause inequality. |
| §4.3, consequence for N1’s choice of waiting or returning | `n1_choice_stuck` takes a standard flip step. `n1_choice_orders` instantiates [`Std.n1_le`][n1] and refutes the waiting choice’s refinement of return with the fifth clause. |

## Which endpoint?

[`StuckAt`][defs] abbreviates [`Observations.At` with `dead`][obs]. Some finite
run of `Pool.sys` must reach the specified environment state with a nonempty
pool, no thread at bottom, no pool step and no enabled environment move.
A return that empties the pool cannot witness this observation.

* **Two locks.** Each participant has half of each lock, both with invariant
  `emp`. The environment holds m. At `false` it offers one unmarked
  acquisition of ℓ, going to `true`, where it offers nothing. If the thread
  takes ℓ first it waits for m and the table refuses the offer. If it waits
  for m first, the offer is enabled and every run ending at `false` has
  stayed at the start. The latter program **can** be stuck at `true`.
  Exchanging the keys supplies a second environment for the other direction.
* **One lock.** The original [`Std.n1L`, `Std.n1R` and `Std.n1Pre`][n1defs]
  use a lock and a heap location. The local resource includes the observation
  at level one and an unheld half whose invariant protects the cell at that
  location. The N1 declarations specify the local part. We construct the
  stationary partner of §4.3 with the held half using `Pool.Env.still`. The table
  stores a protected part only while a lock is free. The wait therefore
  needs no hypothesis that this heap invariant contains `emp`.

## Reuse and scope

In the [generic API][generic], `pair_test` and `single_test` accept arbitrary
continuations and work for every machine on these pools. Both use a precise
invariant. Only the two-lock test needs `emp` to satisfy it. `fits` checks the
product over all slots, table agreement and validity. `rival_start` and
`holder_start` check the named starts when the known names include the thread
id, lock keys and support of the formula. `contender_named` checks the
permutation and name conditions on the offer, including its lock key.

The counterexamples to `Observations.Order` use an empty stop post, no run
token and a larger set of known names as allowed by `Order.extra`. The positive
four-clause results use `Pool.LeSRev` and its safety conditions. No assumption
about eventual scheduling or release is made. These are open-pool observations
in the standard SC model. They do not assert a closed-program deadlock,
total-mode admissibility of the environments, or a typing derivation for
returning while holding both locks.

## Correspondence

In [`OpenLock.Correspondence`][corr], `stuckAt_iff` holds by reduction.
`order_iff` identifies the extra test with `Pool.ShowsStuckS` on the safety
domain. `on_iff` allows *any* domain, including [`NoFault.Domain`][nf].
`asymmetric_not_le` applies Krishnaswami’s theorem directly to the new order.

`shares_one`, `table_one`, `shares_two` and `table_two` identify the
resources and tables when the formulas match. `move_iff` isolates a difference
between the two rivals. Krishnaswami’s `Pool.Env.acq` permits either mark,
while `contender` permits only an unmarked move. `tr_eq` identifies the joint
transitions after forgetting that bit. `no_inf` proves neither environment
can make infinitely many marked moves. Thus `observations` identifies all five
observations, and `pair_at_acq` transfers the three endpoint facts above to
Krishnaswami’s environment and cells.

The [N1 extension][corrstd] covers the choice itself. `n1_choice_not_shows`
refutes the fifth clause for every valuation and initial knowledge set.
`n1_choice_domain` shows that both programs belong to the no-fault domain
when the names of the valuation and local part are known. The negative
comparison there comes from deadlock.

## Which shares restore the equations?

The following are independent extensions of §§4.3 and 4.11.
In the [standard SC results][wholestd], the thread knows the lock keys and
starts with unheld cells. Each share is a positive rational at most one.
With just the indicated cells and the empty stop post, **each condition
below characterizes both** the forward `Pool.ShowsStuckS` inclusion and
two-way `NoFault.EquivS` with all five observations.

| Programs at the same local part | Necessary and sufficient condition | Theorem in `OpenLock.Whole` |
|---|---|---|
| `forward` and `backward`, two distinct keys, first invariant admits `emp` | At least one share equals one. The other may be arbitrarily small. | `two_iff` |
| `Std.n1L` and `Std.n1R`, one cell of any standard invariant | Its share equals one. | `n1_iff` |

`two_four` and `n1_four` give the original four-clause comparisons and
safety of the two sides at every share. `two_full` and `n1_full` allow
additional resources and arbitrary stop posts. The necessary conditions
in the table concern the exact parts. Varying N1's share keeps its two
programs fixed. Its original precondition specifies a half.

In the [generic API][whole], `acquire_acquire` and `acquire_release` take
arbitrary continuations and stop posts. They require both trees in
`NoFault.Domain`, equivariance of the machine and formula interpretation,
and `NomSepAlg.W1` (support of a join is the union of the supports).
The standard theorems discharge these hypotheses. The positive laws need
no empty-part premise.

* `cycle` restores the same names, table, local part, token and environment
  state in two steps. In Krishnaswami's `ar_isim`, neither unfinished
  stage of this round trip can be dead.
* For `aa_isim`, lack of local faults at a fitting start supplies a share
  at each key. `acqThen` keeps the other share available. If a run deadlocks
  between the two acquisitions, `moves` lets the other order reproduce
  the wait at the same endpoint. Taking a whole lock preserves whether
  the environment can move, for each mark.
* `repartition` preserves fit when the thread and environment split their
  combined part differently. `proper_one` and `proper_pair` use the
  complementary fractions in Krishnaswami's two environments to refute
  the fifth clause. `rival_test` gives the three endpoint facts for
  arbitrary fitting contenders.

**Equivalence allows deadlock.** In `mixed_test` a stationary partner holds
the shared second lock. Both orders can be stuck beside it. Only the first
order has taken the whole lock, so the stronger `Observations.byTable` test
distinguishes them. The commutation proof covers a second acquire. The §4.3
sketch for moving an acquire past an arbitrary typed thread operation
remains outside these results.

## Reproduce

Save the following as `Client.lean` and run from the repository root.

```sh
mod=Silmaril.SSA.Refinement.OpenLock.Standard.Thms
lake --wfail build +$mod
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

```lean
import Silmaril.SSA.Refinement.OpenLock.Standard.Thms

open SSA SSA.Nom SSA.Pool SSA.Std
open SSA.Refinement.OpenLock SSA.Refinement.OpenLock.Standard
open scoped ProdAlg

example :
    let γ := locks (0 : ℕ) 1
    let E := rival (Heap ℕ) PUnit 0 1 (emptyInv ℕ)
    let σ := startCfg (Heap ℕ) {0, 1} {1} (emptyInv ℕ) 2
    StuckAt (modelD16 ℕ).Mt (thrD16 ℕ).sem E {0, 1, 2} (σ (forward.den γ)) ⟨false⟩ ⟨false⟩ ∧
    ¬ StuckAt (modelD16 ℕ).Mt (thrD16 ℕ).sem E {0, 1, 2} (σ (backward.den γ)) ⟨false⟩ ⟨false⟩ := by
  have h := two_locks (t := 2) (D := {0, 1, 2}) (show (0 : ℕ) ≠ 1 by decide)
  exact ⟨h.1, h.2.1⟩

example (γ : Inputs ℕ) :
    let E := holder (Heap ℕ) PUnit γ.2 (invariant γ)
    let σ := startCfg (Heap ℕ) {γ.2} {γ.2} (invariant γ) 2
    let D := insert 2 (supp γ ∪ supp (resource γ).1)
    resource γ ∈ n1Pre.sat γ ∧
    StuckAt (modelD16 ℕ).Mt (thrD16 ℕ).sem E D (σ (n1L.den γ)) .unit .unit ∧
    ¬ StuckAt (modelD16 ℕ).Mt (thrD16 ℕ).sem E D (σ (n1R.den γ)) .unit .unit := by
  intro E σ D
  have h := n1_test (t := 2) (D := D) γ
  exact ⟨resource_sat γ, h.1, h.2.2⟩

#print axioms two_orders
#print axioms n1_orders
#print axioms n1_choice_orders
```

For the correspondence, set `mod=Silmaril.SSA.Refinement.OpenLock.Correspondence.Standard.Thms`
and use this client with the same commands.

```lean
import Silmaril.SSA.Refinement.OpenLock.Correspondence.Standard.Thms

open SSA SSA.Std SSA.Pool SSA.Ref
open SSA.Refinement.OpenLock.Standard SSA.Refinement.OpenLock.Correspondence
open scoped ProdAlg

example (γ : Inputs ℕ) (D : Finset ℕ) :
    ¬ ShowsStuckS (modelD16 ℕ).Mt (thrD16 ℕ).sem (fun _ => ∅) D
      ((CTm9BA.choice n1L n1R).den γ) (n1R.den γ) (resource γ).1 :=
  n1_choice_not_shows γ

#print axioms observations
#print axioms pair_at_acq
#print axioms n1_choice_domain
```

For the share classification, set `mod=Silmaril.SSA.Refinement.OpenLock.Whole.Standard.Thms`
and use the same commands with this client.

```lean
import Silmaril.SSA.Refinement.OpenLock.Whole.Standard.Thms
import Mathlib.Tactic.NormNum

open SSA SSA.Std SSA.Pool SSA.Refinement
open SSA.Refinement.OpenLock.Standard SSA.Refinement.OpenLock.Whole
open scoped ProdAlg

example :
    let R := emptyInv ℕ
    let p := cell2 (Heap ℕ) 0 (LCell.full false R) 1 (halfCell false R)
    NoFault.EquivS (modelD16 ℕ).Mt (thrD16 ℕ).sem (fun _ => ∅) {0, 1}
      (forward.den (locks 0 1)) (backward.den (locks 0 1)) p := by
  intro R p
  have h := two_iff (ℓ := 0) (m := 1) (D := {0, 1})
    (cl := LCell.full false R) (cm := halfCell false R)
    (by decide) (by simp) (by simp) rfl rfl rfl
  exact h.2.mpr (.inl rfl)

example (γ : Inputs ℕ) :
    let c : LCell (Fml ℕ) := ⟨2 / 3, false, invariant γ, by norm_num, by norm_num⟩
    ¬ ShowsStuckS (modelD16 ℕ).Mt (thrD16 ℕ).sem (fun _ => ∅) {γ.2}
      (n1L.den γ) (n1R.den γ) (cell (Heap ℕ) γ.2 c) := by
  intro c h
  have q := (n1_iff (cl := c) γ (Finset.mem_singleton_self _) rfl).1.mp h
  norm_num [c] at q

#print axioms two_iff
#print axioms n1_iff
#print axioms mixed_test
```

[whole]: ../../../../Silmaril/SSA/Refinement/OpenLock/Whole/Thms.lean
[wholestd]: ../../../../Silmaril/SSA/Refinement/OpenLock/Whole/Standard/Thms.lean
[bridge]: ../krishnaswami-bridge.md
[upobs]: ../../../../Silmaril/SSA/KrishnaswamiBridge/Thread/PoolStuck/Defs.lean
[uplaw]: ../../../../Silmaril/SSA/KrishnaswamiBridge/Thread/PoolStuckLaw/Thms.lean
[upstd]: ../../../../Silmaril/SSA/KrishnaswamiBridge/Std/Stuck/Thms.lean
[corr]: ../../../../Silmaril/SSA/Refinement/OpenLock/Correspondence/Thms.lean
[corrstd]: ../../../../Silmaril/SSA/Refinement/OpenLock/Correspondence/Standard/Thms.lean
[nf]: ../../../../Silmaril/SSA/Refinement/NoFault/Defs.lean
[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[standard]: ../../../../Silmaril/SSA/Refinement/OpenLock/Standard/Thms.lean
[defs]: ../../../../Silmaril/SSA/Refinement/OpenLock/Defs.lean
[generic]: ../../../../Silmaril/SSA/Refinement/OpenLock/Thms.lean
[obs]: ../../../../Silmaril/SSA/Refinement/Observations/Defs.lean
[n1defs]: ../../../../Silmaril/SSA/Krishnaswami9BA/Std/UnitPred/Defs.lean
[n1]: ../../../../Silmaril/SSA/Krishnaswami9BA/Std/UnitPred/Thms.lean
