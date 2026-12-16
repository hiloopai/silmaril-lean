module

public import Silmaril.SSA.Refinement.OpenLock.Standard.Defs
import Silmaril.Proofs.SSA.Refinement.OpenLock.Standard.Tests

/-! N1's choice still has a run to the blocked acquisition. -/

public section

namespace SSA.Refinement.OpenLock.Standard.Proofs

open Nom SepAlg Pool Ref SSA.Std
open scoped ProdAlg

noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {ℓ m t : A}

open Observations

/-- Take the left arm by a real base step of the standard nondeterministic flip. -/
private theorem choose_wait (γ : Inputs A) :
    let R := invariant γ
    let E := holder (Heap A) PUnit γ.2 R
    let σ := startCfg (Heap A) {γ.2} {γ.2} R t
    ∃ D', (sys (modelD16 A).Mt (thrD16 A).sem E).step
      (D, σ ((CTm9BA.choice n1L n1R).den γ), .unit) (D', σ (n1L.den γ), .unit) := by
  intro R E σ
  let τ := σ ((CTm9BA.choice n1L n1R).den γ)
  let p := (resource γ).1
  let flip := (modelD16 A).flipS
  let k := flip.pick (n1L.den γ) (n1R.den γ)
  have val : τ.pool.val t =
      some (Tree.node (⟨.inl flip.ch.kind, flip.ch.arg⟩ : (thrSigF A (Fml A) (modelD16 A).sig).Act)
        k, p) := by
    simp only [τ, σ, Cfg.one, FMap.val_single, ↓reduceIte]
    rw [CTm9BA.den_choice, Machine.Sched.thrF_op_bind]
    rfl
  obtain ⟨z, hz⟩ : Fits (thrD16 A).sem τ (E.part .unit) :=
    fits (thr_preciseD16 R) (fun _ h no => (no h).elim) t _
  obtain ⟨f, rest, j⟩ := hz.prod.take (i := Slot.thr t) (Cfg.thr_mem_slots.mpr (by simp [τ, σ, Cfg.one]))
  have join : Join p f z := by simpa [Cfg.part, val] using j
  have step : (modelD16 A).Mt.ActStep flip.ch z.1 ∅ flip.l z.1 :=
    ⟨_, flip.step_eq _, Or.inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  have st := Step.base (sem := (thrD16 A).sem) val rest join step (part_join_iff.mp join).1
  have target : τ.setThr t (k flip.l) (p.1, p.2) = σ (n1L.den γ) := by
    rw [show k flip.l = n1L.den γ from flip.pick_l _ _]
    exact Cfg.one_setThr' _ _ _ _ _ _ _
  rw [target] at st
  exact ⟨_, EStep.mk hz st (Finset.disjoint_empty_left _)⟩

theorem n1_choice_stuck (γ : Inputs A) :
    StuckAt (modelD16 A).Mt (thrD16 A).sem (holder (Heap A) PUnit γ.2 (invariant γ)) D
      (startCfg (Heap A) {γ.2} {γ.2} (invariant γ) t ((CTm9BA.choice n1L n1R).den γ)) .unit .unit := by
  obtain ⟨d, hs⟩ := choose_wait (t := t) (D := D) γ
  exact (n1_test (D := d) (t := t) γ).1.prepend (Relation.ReflTransGen.single (Or.inl hs))

theorem n1_choice_not_le (γ : Inputs A) :
    ¬ Order (modelD16 A).Mt (thrD16 A).sem {dead} (fun _ => ∅) D
      ((CTm9BA.choice n1L n1R).den γ) (n1R.den γ) (resource γ).1 := by
  intro le
  let B : Finset A := D ∪ {γ.2} ∪ supp (invariant γ)
  have ht : γ.2 ∈ B := by simp [B]
  have st := holder_start (W := Heap A) (X := PUnit) (ℓ := γ.2) (R := invariant γ)
    ht (Finset.singleton_subset_iff.mpr ht) Finset.subset_union_right
  exact (n1_test (D := B) (t := γ.2) γ).2.2 (le.extra _ B _ _ _ _
    (Finset.subset_union_left.trans Finset.subset_union_left) st (fun _ => rfl)
    (fits (thr_preciseD16 _) (fun _ h no => (no h).elim) γ.2 _) dead rfl _ (n1_choice_stuck γ))

end

end SSA.Refinement.OpenLock.Standard.Proofs
