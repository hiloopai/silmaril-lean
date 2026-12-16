module

public import Silmaril.SSA.HigherEEC.HeapConnectives

public section

namespace Silmaril.Proofs.SSA.HigherEEC.HeapConnectives

open CategoryTheory Limits
open _root_.SSA (NomSepAlg)
open Silmaril.SSA
open Silmaril.SSA.HeapSlice (Family Hom)
open Silmaril.SSA.HeapLocal (Store)
open Silmaril.SSA.HeapLocal.Algebra
open Silmaril.SSA.HigherEEC.Structural

variable {A H B : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  {b : Bool} (P Q : Alg A H b)

theorem section_pick (f : B → (P ⟶ Q)) (i : B) :
    (pick i).comp (contextSections P Q B f) = linearPoint P Q (f i) := by
  let k : tensorAlg (values A H b B) P ⟶ Q := (indexed B P Q).symm f
  have hk : both (literal i) (𝟙 P) ≫ k = (leftUnit P).hom ≫ f i := by
    apply (cancel_epi (leftUnit P).inv).mp
    rw [Iso.inv_hom_id_assoc, ← Category.assoc]
    exact congrFun ((indexed B P Q).apply_symm_apply f) i
  change pick i ≫ (adjunction A H b).homEquiv _ _ (closedEquiv (values A H b B) P Q k) = _
  rw [← Adjunction.homEquiv_naturality_left]
  change (adjunction A H b).homEquiv _ _ (literal i ≫ closedEquiv (values A H b B) P Q k) = _
  rw [← closed_natural, hk]
  rfl

private theorem apply_point (f : P ⟶ Q) :
    applyHom P Q (linearPoint P Q f) = (dropLeft P.A).comp (underlying f) := by
  change image (unitBox P) (remove P ≫ f) = _
  rw [image_comp, remove_fac]
  rfl

theorem section_apply (f : B → (P ⟶ Q)) :
    applyHom P Q (contextSections P Q B f) =
      (bundleIso B P.A).hom ≫ assemble P.A (fun i => underlying (f i)) := by
  apply (cancel_epi (bundleIso B P.A).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply bundle_ext P.A
  intro i
  have h := congrArg (applyHom P Q) (section_pick P Q f i)
  rw [apply_point] at h
  exact congrArg (addLeft P.A).comp h

theorem linearRight_iff (k : Hom (HeapSlice.tensor (discrete B) P.A) Q.A) :
    LinearRight (discrete B) P Q k ↔
      ∃! f : B → (P ⟶ Q), (bundleIso B P.A).hom ≫ assemble P.A (fun i => underlying (f i)) = k := by
  simp_rw [← section_apply]
  constructor
  · intro hk
    let e := contextSections P Q B
    let g := curryLin P Q hk
    have hg : applyHom P Q (e (e.symm g)) = k :=
      (congrArg (applyHom P Q) (e.apply_symm_apply g)).trans (apply_curryLin P Q hk)
    exact ⟨e.symm g, hg, fun f h => e.injective (applyHom_injective P Q (h.trans hg.symm))⟩
  · rintro ⟨f, rfl, _⟩
    exact applyHom_linear P Q _

theorem return_pick (X : Family A H) (b : Bool) (i : B) :
    inject (Free b X) i ≫ (dataReturn b B X).hom = freeMap b (slot X i) := by
  apply (cancel_epi (leftUnit (Free b X)).hom).mp
  change (leftUnit (Free b X)).hom ≫
    ((leftUnit (Free b X)).inv ≫ both (freeMap b (pick i)) (𝟙 (Free b X))) ≫
      (joinFree b (discrete B) X ≫ freeMap b (bundleIso B X).hom) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, joinFree_left, joinFree_leftUnit, both_id]
  simp only [Category.id_comp, Category.assoc, freeMap, ← Functor.map_comp]
  rfl

end Silmaril.Proofs.SSA.HigherEEC.HeapConnectives
