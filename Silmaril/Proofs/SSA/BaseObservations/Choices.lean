module

public import Silmaril.SSA.FreshRefill.Run.Thms

public section

namespace SSA.BaseObservations.Vector.Proofs

open Nom SepAlg Ref FreshRefill
open scoped Pointwise

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {n : ℕ}
  {γ : I.env Γ} {D B : Finset N} {δ : I.env (context I n Γ)}

/-- Move an ordered tuple to any avoiding context where its renamed keys fit. -/
theorem move (hc : Choices I n γ D δ B) (π : FinPerm N) {T : Finset N}
    (h : Disjoint (B.map π.toEmbedding) T) :
    Choices I n (π • γ) T (π • δ) (B.map π.toEmbedding) := by
  induction n generalizing Γ D B T with
  | zero =>
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨rfl, Finset.map_empty _⟩
  | succ n ih =>
    obtain ⟨x, _, C, hc, rfl⟩ := hc
    rw [Finset.map_insert, Finset.disjoint_insert_left] at h
    refine ⟨π x, h.1, _, ?_, Finset.map_insert _ _ _⟩
    rw [I.ofName_smul]
    apply ih hc
    apply Finset.disjoint_insert_right.mpr
    exact ⟨by simpa using (Finset.disjoint_insert_right.mp (count hc).2).1, h.2⟩

theorem bound (hc : Choices I n γ D δ B) :
    supp (𝔸 := N) δ ⊆ supp γ ∪ B := by
  induction n generalizing Γ D B with
  | zero => rw [hc.1]; exact Finset.subset_union_left
  | succ n ih =>
    obtain ⟨x, _, C, hc, rfl⟩ := hc
    apply (ih hc).trans
    rw [supp_cons γ (A := .base I.loc) (I.ofName x), Finset.union_assoc]
    exact Finset.union_subset_union_right
      ((Finset.union_subset_union_left (supp_ofName_subset x)).trans_eq (Finset.singleton_union _ _))

theorem moved (hc : Choices I n γ (supp γ) δ B) (π : FinPerm N) :
    Choices I n (π • γ) (supp (π • γ)) (π • δ) (B.map π.toEmbedding) := by
  apply move hc
  rw [supp_smul]
  exact (Finset.disjoint_map _).mpr (count hc).2

end SSA.BaseObservations.Vector.Proofs
