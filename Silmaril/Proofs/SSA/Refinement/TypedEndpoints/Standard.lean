module

public import Silmaril.SSA.Refinement.TypedEndpoints.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlong.Thms
public import Silmaril.SSA.Refinement.OpenLock.Standard.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.TEqChoice.Thms

/-!
# I0 on the standard typed machine

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.4.
Use his heap outcome theorem and the typed restriction on ghost actions.
-/

public section

namespace SSA.Refinement.TypedEndpoints.Proofs

open Nom SSA.Std Ref Machine

variable {A : Type} [DecidableEq A] [Infinite A]

theorem standard_I0 (a : (modelD16 A).sig.Act) (w : Heap A) :
    (modelD16 A).Mt.step a w ≠ some ∅ := by
  intro eq
  have allowed := only_mem (show (modelD16 A).Mt.step a w ≠ none by rw [eq]; exact Option.some_ne_none _)
  obtain ⟨k, v⟩ := a
  cases k with
  | inl k =>
    obtain ⟨_, h⟩ := step_nonemptyD16 _ ((mt_stepD16 ..).symm.trans eq)
    exact h
  | inr g =>
    cases g with
    | inhale _ => exact allowed
    | exhale _ => exact allowed
    | new => exact allowed
    | observe s =>
      rw [show (modelD16 A).Mt.step ⟨.inr (.observe s), v⟩ w = _ from only_step_of allowed w] at eq
      change orFault _ = some ∅ at eq
      rw [orFault_eq_some eq, orFault, ite_eq_left rfl] at eq
      cases eq

open Pool OpenLock.Standard

/-- Discarding a flip before the second lock program preserves both answers
at the rival observer. One endpoint is possible and the other is impossible. -/
theorem rival_endpoints (ℓ m t : A) (ne : ℓ ≠ m) :
    let R := emptyInv A
    let D := insert t ({ℓ, m} ∪ supp R)
    let c := (CTm9BA.choice backward backward).den (locks ℓ m)
    let E := OpenLock.rival (Heap A) PUnit ℓ m R
    let σ := OpenLock.startCfg (Heap A) {ℓ, m} {m} R t c
    Pool.StuckAt (modelD16 A).Mt (thrD16 A).sem E D σ ⟨false⟩ ⟨true⟩ ∧
      ¬ Pool.StuckAt (modelD16 A).Mt (thrD16 A).sem E D σ ⟨false⟩ ⟨false⟩ := by
  intro R D c E σ
  have start := OpenLock.rival_start (W := Heap A) (X := PUnit)
    (D := D) (ℓ := ℓ) (m := m) (t := t) (R := R) (by simp [D]) (by grind) (by grind)
  have safe := (two_orders (D := D) ne (by simp [D]) (by simp [D])).1.2.safe
  have refl := TEqRev.refl mt_noInventD16 Heap.w1 monotone_const monotone_const start.part safe
  have typed := (modelD16 A).flipS.teq_choice_of_relHalf mt_noInventD16 Heap.w1
    monotone_const monotone_const start.part safe safe refl.unfold.seg.left
  erw [← CTm9BA.den_choice backward backward (locks ℓ m)] at typed
  have eq := equiv_of_teq Heap.w1 (ModelD16.mt_persAct localActD16 Heap.w1)
    mt_equivariantD16 mt_noInventD16 (thrD16 A).sem_smul standard_I0 monotone_const monotone_const typed
  have both (b : Bool) := stuckAt_iff (E := E) eq subset_rfl start (stopOk_empty _) (q' := ⟨b⟩)
    (OpenLock.fits (thr_preciseD16 R) (fun _ _ _ => rfl) t c)
  obtain ⟨_, no, yes⟩ := two_locks (D := D) (t := t) ne
  exact ⟨(both true).mpr yes, fun hit => no ((both false).mp hit)⟩

end SSA.Refinement.TypedEndpoints.Proofs
