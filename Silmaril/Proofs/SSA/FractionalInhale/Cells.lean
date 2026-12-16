module

public import Silmaril.SSA.FractionalInhale.Defs

/-! # Agreement and support for two shares of a name-bearing cell -/

public section

namespace Silmaril.SSA.FractionalInhale.Proofs

open _root_.SSA _root_.SSA.Nom SepAlg
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

theorem halves_join (l m : A) : Join (half l m) (half l m) (whole l m) := by
  apply FMap.join_iff.mpr
  intro a
  by_cases h : a = l
  · subst a
    simp only [half, whole, FMap.val_single_self, OJoin, LCell.cjoin_iff]
    norm_num [halfCell, LCell.full]
  · simp only [half, whole, FMap.val_single_of_ne h, OJoin]

theorem supp_half (l m : A) : supp (𝔸 := A) (half l m) = {l, m} := by
  simp [half, FMap.supp_eq, LCell.supp_eq, halfCell, supp_name]

theorem supp_request (l : A) : supp (𝔸 := A) (request l) = {l} := by
  refine Finset.Subset.antisymm ?_ ?_
  · refine supp_subset fun π hπ => ?_
    ext m : 2
    rw [Fam.smul_sat]
    change π • ({half l (π⁻¹ • m)} : Set _) = {half l m}
    rw [Set.smul_set_singleton, smul_half, hπ l (by simp)]
    change {half l (π • (π⁻¹ • m))} = ({half l m} : Set _)
    rw [smul_inv_smul]
  · rw [← supp_name l]
    refine supp_subset fun π hπ => ?_
    have h := (request l).smul_mem hπ (a := l) (p := half l l) rfl
    change π • half l l = half l (π l) at h
    rw [smul_half] at h
    exact Finset.singleton_injective (congrArg FMap.dom h)

theorem inhale_iff (l m : A) : (inhaleSet (request l) (half l m)).Nonempty ↔ m = l := by
  constructor
  · rintro ⟨_, y, p, w, hp, hj, hd, _⟩
    change p = half l y at hp
    subst p
    obtain ⟨z, hz, _⟩ := FMap.join_val_some hj (FMap.val_single_self l _) (FMap.val_single_self l _)
    have h : m = y := (LCell.cjoin_iff.mp hz).1
    subst y
    rw [supp_prod, supp_half, supp_request, supp_name] at hd
    by_contra hn
    exact Finset.disjoint_left.mp hd (show m ∈ _ from by simp [hn]) (by simp)
  · rintro rfl
    refine ⟨_, m, half m m, whole m m, rfl, halves_join m m, ?_, rfl⟩
    rw [supp_prod, supp_name, supp_half, supp_request]
    simp

end Silmaril.SSA.FractionalInhale.Proofs
