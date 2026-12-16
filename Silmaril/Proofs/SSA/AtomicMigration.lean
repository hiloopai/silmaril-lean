module

public import Silmaril.SSA.AtomicMigration.Defs

/-! Comparing atomic allocation before and after Neel Krishnaswami's
change of the knowledge clause in *ssa-v2*, concurrent/ra/cas.md §3.4. -/

public section
namespace SSA.AtomicMigration.Proofs

open Nom SepAlg RAV Atomic
open scoped Pointwise ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

theorem meaning_smul (π : FinPerm A) {a : A} {V : RA.View A} {p : APart A A A}
    (h : p ∈ meaning a V) : π • p ∈ meaning (π • a) (π • V) := by
  change p = emp at h
  change π • p = emp
  rw [h, NomSepAlg.smul_emp]

theorem old_triple_iff (s : Finset A) :
    ATriple meaning family s (fun _ => {emp}) (allocate A) (fun _ _ => Set.univ) ↔
      s.Nonempty := by
  constructor
  · intro h
    have hs := h s RA.View.zero emp Finset.Subset.rfl (by simp [RA.View.supp_zero]) rfl
    obtain ⟨a, ha, _⟩ := (aSafe_allocAt_iff599.mp hs).2.2
    exact ⟨a, by simpa only [supp_name, Finset.singleton_subset_iff] using ha⟩
  · rintro ⟨a, ha⟩
    have hk : supp (𝔸 := A) a ⊆ s := by simpa only [supp_name, Finset.singleton_subset_iff] using ha
    have ht := ATriple.allocAt (app := family) monotone (w := .num 0) hk
      (fun v => precise (family a v)) (by simp [Val.supp_num])
    exact ht.conseq Finset.Subset.rfl (fun _ => subset_rfl) (fun _ _ => Set.subset_univ _)

theorem old_safe_iff (D : Finset A) :
    ASafe599 meaning family (fun _ => Set.univ) (fun _ => ∅)
      D RA.View.zero (allocate A) emp ↔ D.Nonempty := by
  constructor
  · intro hs
    obtain ⟨a, ha, _⟩ := (aSafe_allocAt_iff599.mp hs).2.2
    exact ⟨a, by simpa only [supp_name, Finset.singleton_subset_iff] using ha⟩
  · intro h
    exact (old_triple_iff D).2 h D RA.View.zero emp Finset.Subset.rfl (by simp [RA.View.supp_zero]) rfl

end SSA.AtomicMigration.Proofs
