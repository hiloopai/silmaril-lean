module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Evaluation

/-! Finite supports and moving existential witnesses into a given infinite set. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open World
variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : World 𝔸}

omit [Infinite 𝔸] in
theorem moveSet (A : Set 𝔸) (hi : A.Infinite) (S B : Finset 𝔸) (d : Disjoint B S) :
    ∃ π : FinPerm 𝔸, (∀ x ∈ S, π x = x) ∧ ∀ x ∈ B, π x ∈ A := by
  classical
  let _ := (hi.sdiff S.finite_toSet).to_subtype
  let f : B ↪ ↥(A \ ↑S) := (Fintype.equivFin B).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  let g := fun a => if h : a ∈ B then (f ⟨a, h⟩).val else a
  have j : Set.InjOn g B := by
    intro x hx y hy e
    simp only [g, dite_eq_left (show x ∈ B from hx), dite_eq_left (show y ∈ B from hy)] at e
    exact congrArg Subtype.val (f.injective (Subtype.ext e))
  obtain ⟨π, u, v⟩ := exists_perm_extend B g j
  refine ⟨π, fun x hx => v x (fun h => Finset.disjoint_left.mp d h hx) ?_, ?_⟩
  · intro a ha
    simp only [g, dite_eq_left ha]
    exact fun e => (f ⟨a, ha⟩).property.2 (e.symm ▸ hx)
  · intro a ha
    rw [u _ ha, show g a = (f ⟨a, ha⟩).val by simp only [g, dite_eq_left ha]]
    exact (f ⟨a, ha⟩).property.1

theorem move (x : X) {y : Y} (hy : D.Knows y) :
    ∃ π : FinPerm 𝔸, π • y = y ∧ D.Knows (π • x) := by
  obtain ⟨π, h, k⟩ := moveSet D.names D.within (supp y) (supp x \ supp y) Finset.sdiff_disjoint
  refine ⟨π, smul_eq_of_fixes_supp h, fun a ha => ?_⟩
  have m := mem_supp_smul.mp (show a ∈ supp (π • x) from ha)
  have e : π (π⁻¹ a) = a := by simp
  rw [← e]
  by_cases l : π⁻¹ a ∈ supp y
  · rw [h _ l]; exact hy l
  · exact k _ (Finset.mem_sdiff.mpr ⟨m, l⟩)

@[simp] theorem knows_pair (x : X) (y : Y) : D.Knows (x, y) ↔ D.Knows x ∧ D.Knows y := by
  simp [Knows, supp_prod, Set.union_subset_iff]

@[simp] theorem knows_inl (x : X) : D.Knows (Sum.inl x : X ⊕ Y) ↔ D.Knows x := by
  simp only [Knows, supp_inl]

@[simp] theorem knows_inr (y : Y) : D.Knows (Sum.inr y : X ⊕ Y) ↔ D.Knows y := by
  simp only [Knows, supp_inr]

@[simp] theorem knows_unit (x : Unit) : D.Knows x := by simp [Knows, Std.supp_punit]

theorem knows_val {A : sig.Ty} (v : Tm sig .pure Γ A) {γ : (I).env Γ} (h : D.Knows γ) :
    D.Knows ((I).val v γ) := fun _ i => h (supp_val («I» := I) v γ i)

end SSA.HeapTest
