module

public import Silmaril.SSA.HeapSlice.Defs

public section

namespace Silmaril.SSA.HeapSlice.Proofs

open _root_.SSA.Nom

variable {A X Y : Type*} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]

theorem confined {x y : X} {s t : Finset A} (hs : s ⊆ supp x) (ht : t ⊆ supp y)
    (e : Res.mk s x = Res.mk t y) :
    supp x \ s = supp y \ t ∧ ∃ π : FinPerm A, π • x = y ∧ s.map π.toEmbedding = t ∧
      (∀ a ∈ supp x \ s, π a = a) ∧ (∀ a ∉ s ∪ t, π a = a) := by
  have publicEq : supp x \ s = supp y \ t := by rw [← Res.supp_mk, ← Res.supp_mk, e]
  obtain ⟨π, hπ, h⟩ := Res.mk_eq_mk.mp e
  change π • x = y at hπ
  obtain ⟨ρ, onS, off⟩ := exists_perm_extend s π π.injective.injOn
  have hits (a : A) (ha : a ∈ s) : π a ∈ t := (h a (hs ha)).2.mp ha
  have fixes (a : A) (ha : a ∉ s ∪ t) : ρ a = a := by
    simp only [Finset.mem_union, not_or] at ha
    exact off a ha.1 (fun b hb eq => ha.2 (eq ▸ hits b hb))
  have outside (a : A) (ha : a ∈ supp x \ s) : ρ a = a := by
    apply fixes
    have hy := publicEq ▸ ha
    simp only [Finset.mem_union, not_or]
    exact ⟨(Finset.mem_sdiff.mp ha).2, (Finset.mem_sdiff.mp hy).2⟩
  refine ⟨publicEq, ρ, ?_, ?_, outside, fixes⟩
  · rw [← hπ]; apply smul_eq_of_eqOn_supp
    intro a ha
    by_cases k : a ∈ s
    · exact onS a k
    · exact (outside a (Finset.mem_sdiff.mpr ⟨ha, k⟩)).trans ((h a ha).1 k).symm
  · ext a; rw [Finset.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      simpa [onS b hb] using hits b hb
    · intro ha
      have hb : π⁻¹ a ∈ supp x := mem_supp_smul.mp (hπ.symm ▸ ht ha)
      have k : π⁻¹ a ∈ s := (h _ hb).2.mpr (by simpa using ha)
      exact ⟨_, k, by simp [onS _ k]⟩

theorem normalized_eq_iff {x y : X} {s t : Finset A} (hs : s ⊆ supp x) (ht : t ⊆ supp y) :
    Res.mk s x = Res.mk t y ↔ ∃ π : FinPerm A, π • x = y ∧ s.map π.toEmbedding = t ∧
      (∀ a ∈ supp x \ s, π a = a) := by
  constructor
  · intro e
    obtain ⟨_, π, hv, hm, fix, _⟩ := confined hs ht e
    exact ⟨π, hv, hm, fix⟩
  · rintro ⟨π, rfl, rfl, fix⟩
    rw [← Res.smul_mk]
    exact (smul_eq_of_fixes_supp (by rwa [Res.supp_mk])).symm

theorem fresh (o : Res A X) (b : Finset A) :
    ∃ s x, o = Res.mk s x ∧ s ⊆ supp x ∧ Disjoint s b := by
  obtain ⟨s, x, e, h⟩ := Res.exists_rep_disjoint o b
  exact ⟨s ∩ supp x, x, e.trans (Res.mk_inter_supp s x).symm,
    Finset.inter_subset_right, h.mono_left Finset.inter_subset_left⟩

theorem apart (o : Res A X) (p : Res A Y) (b : Finset A) :
    ∃ s x t y, o = Res.mk s x ∧ p = Res.mk t y ∧ s ⊆ supp x ∧ t ⊆ supp y ∧
      Disjoint s (b ∪ supp y) ∧ Disjoint t (b ∪ supp x) := by
  obtain ⟨s, x, hx, hs, ds⟩ := fresh o (b ∪ supp p)
  obtain ⟨t, y, hy, ht, dt⟩ := fresh p (b ∪ supp x)
  refine ⟨s, x, t, y, hx, hy, hs, ht, ?_, dt⟩
  rw [hy, Res.supp_mk] at ds
  refine Finset.disjoint_left.mpr fun a ha hab => ?_
  by_cases hat : a ∈ t
  · exact Finset.disjoint_left.mp dt hat (Finset.mem_union_right _ (hs ha))
  · apply Finset.disjoint_left.mp ds ha
    simpa [hat] using hab

end Silmaril.SSA.HeapSlice.Proofs
