module

public import Silmaril.SSA.Refinement.IntermediateFault.Defs
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Setup
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Replay
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Original
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Fault

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.11
at `1df3cb17934d33043540b19d20eeca6dc938c1b3`. See `NOTICES/KrishnaswamiSSA`.

Silmaril's witness for the intermediate soundness premise of
`Pool.ShowsLeS.poolLe₂`. The two replacements satisfy the safety-based
order, the two relevant trees are valid on runs, and the starting pool is
sound. The unchanged receiver can fault after the first replacement.
The comparison of observations still holds. See
`docs/ssa/ssa-v2/comparisons/intermediate-fault.md` for a client.
-/

public section

namespace SSA.Refinement.IntermediateFault

open Nom SepAlg Pool
open scoped ProdAlg Pointwise
attribute [local instance] tokens parts

variable {D : Finset ℕ} {σ : Config} {p : Resource}

/-! ## Model and premises -/

theorem w1 : NomSepAlg.W1 ℕ World := Machine.DetCounter.tok_w1

theorem equivariant : machine.Equivariant := Proofs.equivariant

theorem noInvent : machine.NoInvent := Proofs.noInvent

theorem localAct (a : sig.Act) : machine.LocalAct a := Proofs.localAct a

theorem persAct (a : sig.Act) : machine.PersAct a := (localAct a).persAct

theorem sem_equivariant (π : FinPerm ℕ) (φ : PUnit) (r : Resource) (h : r ∈ sem φ) :
    π • r ∈ sem (π • φ) := Proofs.sem_equivariant π φ r h

/-- Defined actions never block. An undefined action still faults. -/
theorem progress (a : sig.Act) (w : World) : machine.step a w ≠ some ∅ :=
  Proofs.progress a w

/-- Exactly the possible steps, including both outcomes on the owned token. -/
theorem act_iff (k : Op) {w w' : World} {B : Finset ℕ} :
    machine.ActStep ⟨k, .unit⟩ w B .unit w' ↔
      B = ∅ ∧ (k = .spend ∧ w = .held ∨ k = .skip ∧ w' = w) :=
  Proofs.act_iff k

theorem live : original.pool.dom = names ∧ original.out.dom = ∅ := Proofs.live

theorem entries : original.pool.val 0 = some (receiver, handle) ∧
    original.pool.val 1 = some (child, owned) ∧ original.pool.val 2 = some (done, emp) :=
  Proofs.entries

theorem known : Known idle names original .unit := Proofs.known

theorem permits : StopOk sem (fun _ => sem .unit) (original.tok.val 1) ∧
    StopOk sem (fun _ => ∅) (original.tok.val 2) := Proofs.permits

/-- The two orders include contextual observations in every fitting named environment. -/
theorem child_le : LeSRev machine sem (fun _ => sem .unit) D child (call .spend child) owned :=
  Proofs.child_le

theorem return_le : LeSRev machine sem (fun _ => ∅) D done (call .skip done) emp :=
  Proofs.return_le

/-- The replaced child cannot return and may leave either part. -/
theorem child_valid :
    ValidRuns machine sem (fun _ => ∅) (fun _ => sem .unit) D (call .spend child) owned :=
  Proofs.child_valid

/-- The second thread, before replacement, cannot stop. -/
theorem return_valid : ValidRuns machine sem (fun _ => Set.univ) (fun _ => ∅) D done emp :=
  Proofs.return_valid

/-! ## All original runs and one complete run -/

theorem original_sound : Sound machine sem idle (names, original, .unit) :=
  Proofs.original_sound

/-- Every reachable stopped entry for 1 contains the exclusive token. -/
theorem original_deposit (hr : (sys machine sem idle).Reach (names, original, .unit) (D, σ, .unit))
    (he : σ.th.val 1 = some (.unit, .stopped p)) : p = owned :=
  Proofs.original_deposit hr he

theorem owned_ne_emp : owned ≠ emp := fun h => by cases congrArg Prod.fst h

theorem original_steps :
    Pool.Step machine sem original emp 1 ∅ ∅ (deposit original owned) ∧
    Pool.Step machine sem (deposit original owned) emp 0 ∅ ∅ (collect (deposit original owned) owned) :=
  Proofs.original_steps

theorem original_ends : ∃ σ, Ends machine sem idle names original .unit σ .unit ∧
    σ.out.val 0 = some (.unit, owned) ∧ σ.out.val 2 = some (.unit, emp) :=
  Proofs.original_ends

/-! ## A fault of the unchanged thread -/

theorem middle_known : Known idle names middle .unit := Proofs.middle_known

/-- The intermediate state fits and has no immediate local fault. -/
theorem middle_ok : Ok machine sem idle (names, middle, .unit) := Proofs.middle_ok

/-- Child spends and stops, then the receiver joins. No new names or observer moves. -/
theorem middle_steps :
    Pool.Step machine sem middle emp 1 ∅ ∅ discarded ∧
    Pool.Step machine sem discarded emp 1 ∅ ∅ (deposit discarded emp) ∧
    Pool.Step machine sem (deposit discarded emp) emp 0 ∅ ∅ exposed :=
  Proofs.middle_steps

theorem middle_deposit :
    (sys machine sem idle).Reach (names, middle, .unit) (names, deposit discarded emp, .unit) ∧
    (deposit discarded emp).th.val 1 = some (.unit, .stopped emp) :=
  ⟨Proofs.middle_deposit, Proofs.empty_deposit⟩

theorem middle_reaches : (sys machine sem idle).Reach (names, middle, .unit) (names, exposed, .unit) :=
  Proofs.middle_reaches

theorem receiver_fault : exposed.pool.val 0 = some (call .spend done, emp) ∧
    ThrFault machine sem names (call .spend done) emp (exposed.tok.val 0) :=
  ⟨Proofs.exposed_entry, .act rfl (join_emp _) rfl⟩

/-- The base action is undefined even on the product of all the actual parts. -/
theorem exposed_fault : Fault machine sem exposed emp := Proofs.exposed_fault

theorem middle_not_sound : ¬ Sound machine sem idle (names, middle, .unit) := Proofs.middle_not_sound

/-! ## Boundaries of the replacement rules -/

/-- The domain hypothesis in `ShowsLeS.poolLe₂_valid` fails. -/
theorem original_not_two : ¬ original.pool.dom ⊆ {1, 2} := by
  rw [live.1]
  decide

/-- The safety-based rule requires nodewise goodness even of the receiver. -/
theorem original_not_good : ¬ GoodRev machine sem names original emp := Proofs.original_not_good

/-- A receiver that never faults in the original pool can fail validity on runs
as a returning thread, whatever return postcondition is chosen. -/
theorem receiver_not_valid (Post : Finset ℕ → Set (PUnit × Resource)) :
    ¬ ValidRuns machine sem Post (fun _ => ∅) names receiver handle :=
  Proofs.receiver_not_valid

/-- Skipping in thread 2 and retaining the token in thread 1 restores the original state. -/
theorem replay : (sys machine sem idle).step (names, target, .unit) (names, middle, .unit) ∧
    (sys machine sem idle).step (names, middle, .unit) (names, original, .unit) :=
  ⟨Proofs.target_step, Proofs.middle_step⟩

theorem target_not_sound : ¬ Sound machine sem idle (names, target, .unit) :=
  fun h => middle_not_sound (h.step replay.1)

/-- The actual conclusion of the two-replacement rules holds in this example. -/
theorem pool_le : PoolLe machine sem idle names original target .unit := Proofs.pool_le

/-- The validity hypotheses about 1 and 2 do not supply intermediate soundness. -/
theorem obstruction :
    Sound machine sem idle (names, original, .unit) ∧
    ValidRuns machine sem (fun _ => ∅) (fun _ => sem .unit) names (call .spend child) owned ∧
    ValidRuns machine sem (fun _ => Set.univ) (fun _ => ∅) names done emp ∧
    ¬ Sound machine sem idle (names, middle, .unit) ∧ PoolLe machine sem idle names original target .unit :=
  ⟨original_sound, child_valid, return_valid, middle_not_sound, pool_le⟩

end SSA.Refinement.IntermediateFault
