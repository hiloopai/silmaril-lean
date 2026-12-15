module

public import Silmaril.SSA.Krishnaswami.Model.LockNames.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.LockNames.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/LockNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.LockNames

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
/-- `R` is precise. -/
theorem listFam_determinate (l : 𝔸) : (listFam l).Determinate :=
  proof_listFam_determinate l

/-! ## The steps of the lock -/

theorem step_relA_eq {l a : 𝔸} (ha : a ≠ l) {w₀ w : Heap 𝔸} (hj : Join w₀ (cell2 l a) w) :
    (HM 𝔸).step (relA l) w = some {Res.mk ∅ ((), w₀)} :=
  proof_step_relA_eq ha hj

section Steps

variable {X : Type} [Nominal 𝔸 X] {l : 𝔸}

/-- A step of `inhale R`: it adds `[l ↦ a, a ↦ 0]`, and `a` is private to the step. -/
theorem step_acq_inv {κ : (GS 𝔸).R (acqA l) → Tree (GS 𝔸).R X} {w w' : Heap 𝔸}
    {B : Finset 𝔸} {c' : Tree (GS 𝔸).R X}
    (h : (HM 𝔸).Step (Tree.node (acqA l) κ) w B c' w') :
    ∃ a, a ≠ l ∧ a ∈ B ∧ Join w (cell2 l a) w' ∧ c' = κ () ∧
      Avoids B (Tree.node (acqA l) κ) :=
  proof_step_acq_inv h

/-- A step of `exhale R`, from a state with a heap of `R`. -/
theorem step_rel_inv {κ : (GS 𝔸).R (relA l) → Tree (GS 𝔸).R X} {w₀ w w' : Heap 𝔸}
    {B : Finset 𝔸} {c' : Tree (GS 𝔸).R X} {a : 𝔸} (ha : a ≠ l) (hj : Join w₀ (cell2 l a) w)
    (h : (HM 𝔸).Step (Tree.node (relA l) κ) w B c' w') : c' = κ () ∧ w' = w₀ :=
  proof_step_rel_inv ha hj h

end Steps

/-! ## The triple of the local reading -/

/-- The second `inhale`: the name it gives is not the one the thread has. -/
theorem lockRest_step {l : 𝔸} {v : Val 𝔸} {w w₁ : Heap 𝔸} {B : Finset 𝔸}
    {c₁ : Tree (GS 𝔸).R PUnit} (h : (HM 𝔸).Step (lockRest l v) w B c₁ w₁) :
    ∃ a, a ≠ l ∧ Val.name a ≠ v ∧ Join w (cell2 l a) w₁ ∧
      c₁ = Tree.node (readA l) fun x' => Tree.node (relA l) fun _ =>
        Machine.twiceEnd faultA v x' :=
  proof_lockRest_step h

/-- What follows the first `release` does not fault. -/
theorem not_faults_lockRest (l : 𝔸) (v : Val 𝔸) (w : Heap 𝔸) :
    ¬ (HM 𝔸).Faults (lockRest l v) w :=
  proof_not_faults_lockRest l v w

/-- What follows the first `release` leaves the state as it is. -/
theorem exits_lockRest {l : 𝔸} {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {z : PUnit}
    (hex : (HM 𝔸).Exits (lockRest l v) w B z w') : w' = w :=
  proof_exits_lockRest hex

/-- The local reading of the thread does not fault. -/
theorem not_faults_lockThread (l : 𝔸) (w : Heap 𝔸) : ¬ (HM 𝔸).Faults (lockThread l) w :=
  proof_not_faults_lockThread l w

/-- The local reading of the thread leaves the state as it is. -/
theorem exits_lockThread {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {z : PUnit}
    (hex : (HM 𝔸).Exits (lockThread l) w B z w') : w' = w :=
  proof_exits_lockThread hex

/-- par 8.4, the counterexample: the local reading has the triple `emp ⟶ emp`. -/
theorem lockThread_triple (l : 𝔸) :
    (HM 𝔸).Triple (lockThread l) {emp} {q | q.2 = emp} :=
  proof_lockThread_triple l

/-! ## It faults in the machine with the locks -/

/-- par 8.4, the counterexample: in the machine with the locks, for any locks whose `acquire` is
`inhale R` and whose `release` is `exhale R`, over any machine that reads `read l` and the fault as
the machine on heaps does, the thread faults from `[l ↦ a, a ↦ 0]` with the lock free. -/
theorem lockThread_faults {M' : Machine 𝔸 (GS 𝔸) (Heap 𝔸)} (ℒ : M'.Locks Unit) {l : 𝔸}
    (hopA : ℒ.op (acqA l) = some (.acq ())) (hopR : ℒ.op (relA l) = some (.rel ()))
    (hokA : ℒ.ok (acqA l) ()) (hokR : ℒ.ok (relA l) ()) (hopD : ℒ.op (readA l) = none)
    (hopF : ℒ.op faultA = none)
    (hD : ∀ w, M'.step (readA l) w = (HM 𝔸).step (readA l) w)
    (hF : ∀ w, M'.step faultA w = none) (a : 𝔸) :
    (Machine.lockMachine ℒ).Faults (lockThread l) (cell2 l a, (Free.some {()} : Free Unit)) :=
  proof_lockThread_faults ℒ hopA hopR hokA hokR hopD hopF hD hF a

/-- No locks of the machine with ghost steps have `inhale R` as `acquire` and guard a heap of `R`:
taking `[l ↦ a, a ↦ 0]` as it is is not a step of `inhale R`.  So the hypothesis on names of
`ghostLocks` cannot be dropped. -/
theorem not_locks_inhale (ℒ : (HM 𝔸).Locks Unit) {l : 𝔸} {i : Unit}
    (hop : ℒ.op (acqA l) = some (.acq i)) (hok : ℒ.ok (acqA l) ()) (a : 𝔸) :
    cell2 l a ∉ ℒ.R i :=
  proof_not_locks_inhale ℒ hop hok a

omit [Infinite 𝔸] in
theorem supports_takeThread (l : 𝔸) :
    Supports (↑({l} : Finset 𝔸) : Set 𝔸) (takeThread l) :=
  proof_supports_takeThread l

/-- The reading with `take` faults: the second `take` may give the heap that the first gave. -/
theorem takeThread_faults (l : 𝔸) : (MT 𝔸).Faults (takeThread l) emp :=
  proof_takeThread_faults l

/-- par 8.7: the counterexample of par 8.4 is not one for `take`.  The reading with `take` has no
triple from `emp`, so the rule of `par` with locks says nothing of the thread. -/
theorem takeThread_no_triple (l : 𝔸) (Q : Set (PUnit × Heap 𝔸)) :
    ¬ (MT 𝔸).Triple (takeThread l) {emp} Q :=
  fun hT => (hT emp rfl emp emp (join_emp emp)).1 (takeThread_faults l)

/-- The lock that guards `R`, with `take R` for `acquire` and `exhale R` for `release`. -/
noncomputable def listLocks (l : 𝔸) : (MT 𝔸).Locks Unit :=
  Machine.takeLocks (heapMachine 𝔸) Heap.w1 (s := fun _ : Unit => ()) (fun _ => listFam l)
    (fun _ => ()) (fun _ => listFam_determinate l) (fun _ _ _ _ => rfl)
    (fun i j _ => Subsingleton.elim i j)

/-- The state of `takeThread_faults_lock` is one of the rule of `par` with locks. -/
theorem takeThread_state_mem {l a : 𝔸} (ha : a ≠ l) :
    (cell2 l a, (Free.some {()} : Free Unit)) ∈
      star (Machine.up Unit ({emp} : Set (Heap 𝔸))) (Machine.LockInv (listLocks l)) :=
  (listLocks l).single_mem (i := ()) ⟨a, ha, rfl⟩

end SSA.LockNames
