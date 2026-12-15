module

public import Silmaril.SSA.Krishnaswami.Nom.Support.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Support.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} {X Y : Type*}

theorem proof_exists_supports_prod [DecidableEq 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y] (p : X × Y) :
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) p := by
  obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) p.1
  obtain ⟨t, ht⟩ := Nominal.exists_supports (𝔸 := 𝔸) p.2
  refine ⟨s ∪ t, fun π hπ => ?_⟩
  have h1 : π • p.1 = p.1 := hs π fun a ha => hπ a (by simp [Finset.mem_coe.mp ha])
  have h2 : π • p.2 = p.2 := ht π fun a ha => hπ a (by simp [Finset.mem_coe.mp ha])
  exact Prod.ext h1 h2

theorem proof_exists_supports_sum [DecidableEq 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y] (z : X ⊕ Y) :
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) z := by
  cases z with
  | inl x =>
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) x
    exact ⟨s, fun π hπ => congrArg Sum.inl (hs π hπ)⟩
  | inr y =>
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) y
    exact ⟨s, fun π hπ => congrArg Sum.inr (hs π hπ)⟩

namespace Supports

variable [MulAction (FinPerm 𝔸) X] {s t : Set 𝔸} {x : X}

theorem proof_smul_eq_of_eqOn (h : Supports s x) {π ρ : FinPerm 𝔸} (hπρ : ∀ a ∈ s, π a = ρ a) :
    π • x = ρ • x := by
  have h1 : (ρ⁻¹ * π) • x = x := h _ fun a ha => by
    simp [FinPerm.mul_apply, hπρ a ha]
  rw [mul_smul] at h1
  exact inv_smul_eq_iff.mp h1

theorem proof_smul (h : Supports s x) (π : FinPerm 𝔸) : Supports (π '' s) (π • x) := by
  intro σ hσ
  have h1 : (π⁻¹ * σ * π) • x = x := h _ fun a ha => by
    simp [FinPerm.mul_apply, hσ (π a) ⟨a, ha, rfl⟩]
  calc σ • π • x = π • (π⁻¹ * σ * π) • x := by simp [mul_smul]
    _ = π • x := by rw [h1]

end Supports

theorem proof_exists_perm_extend [DecidableEq 𝔸] (s : Finset 𝔸) (f : 𝔸 → 𝔸) (hf : Set.InjOn f s) :
    ∃ ρ : FinPerm 𝔸, (∀ a ∈ s, ρ a = f a) ∧ ∀ z, z ∉ s → (∀ a ∈ s, f a ≠ z) → ρ z = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ρ, h1, h2⟩ := ih (hf.mono (by simp))
    refine ⟨FinPerm.swap (f a) (ρ a) * ρ, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with hca | hcs
      · subst hca
        simp
      · have hca : c ≠ a := fun h => ha (h ▸ hcs)
        have e1 : f c ≠ f a := fun h => hca (hf (by simp [hcs]) (by simp) h)
        have e2 : f c ≠ ρ a := fun h => hca (ρ.injective ((h1 c hcs).trans h))
        rw [FinPerm.mul_apply, h1 c hcs, FinPerm.swap_apply_of_ne_of_ne e1 e2]
    · intro z hz hfz
      have hza : z ≠ a := fun h => hz (by simp [h])
      have hzs : z ∉ s := fun h => hz (by simp [h])
      have hρz : ρ z = z := h2 z hzs fun b hb => hfz b (by simp [hb])
      have e1 : z ≠ f a := fun h => hfz a (by simp) h.symm
      have e2 : z ≠ ρ a := fun h => hza (ρ.injective (hρz.trans h))
      rw [FinPerm.mul_apply, hρz, FinPerm.swap_apply_of_ne_of_ne e1 e2]

section Least

variable [DecidableEq 𝔸] [Infinite 𝔸] [MulAction (FinPerm 𝔸) X] {x : X}

theorem Supports.proof_erase {s t : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) x) (ht : Supports (↑t : Set 𝔸) x)
    {a : 𝔸} (hat : a ∉ t) : Supports ((s.erase a : Finset 𝔸) : Set 𝔸) x := by
  intro π hπ
  -- a name `c` such that `c` and `π c` are both new
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((s ∪ t) ∪ (s ∪ t).image ⇑π⁻¹)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hc
  obtain ⟨⟨hcs, hct⟩, hc'⟩ := hc
  have hds : π c ∉ s := fun h => hc' (π c) (Or.inl h) (by simp)
  -- `x` is fixed by the exchange of `a` and `c`, which fixes `t`
  have hx : FinPerm.swap a c • x = x := ht _ fun b hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun h => hat (h ▸ hb)) (fun h => hct (h ▸ hb))
  have hsup : Supports (FinPerm.swap a c '' (↑s : Set 𝔸)) x := by
    have := hs.proof_smul (FinPerm.swap a c)
    rwa [hx] at this
  -- on that support `π` agrees with the exchange of `c` and `π c`, which fixes `s`
  have hagree : π • x = FinPerm.swap c (π c) • x := by
    apply hsup.proof_smul_eq_of_eqOn
    rintro _ ⟨e, he, rfl⟩
    have he : e ∈ s := he
    by_cases hea : e = a
    · subst hea
      simp
    · have hec : e ≠ c := fun h => hcs (h ▸ he)
      have hed : e ≠ π c := fun h => hds (h ▸ he)
      rw [FinPerm.swap_apply_of_ne_of_ne hea hec, FinPerm.swap_apply_of_ne_of_ne hec hed]
      exact hπ e (by simp [hea, he])
  rw [hagree]
  exact hs _ fun b hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun h => hcs (h ▸ hb)) (fun h => hds (h ▸ hb))

theorem Supports.proof_inter {s t : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) x) (ht : Supports (↑t : Set 𝔸) x) :
    Supports ((s ∩ t : Finset 𝔸) : Set 𝔸) x := by
  have key : ∀ u : Finset 𝔸, Disjoint u t → Supports ((s \ u : Finset 𝔸) : Set 𝔸) x := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simpa using hs
    | insert a u _ ih =>
      intro hd
      rw [Finset.disjoint_insert_left] at hd
      rw [Finset.sdiff_insert]
      exact Supports.proof_erase (ih hd.2) ht hd.1
  have := key (s \ t) Finset.sdiff_disjoint
  rwa [sdiff_sdiff_right_self] at this

end Least

section Supp

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y]

open Classical in
theorem proof_exists_least_supports (x : X) :
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x ∧ ∀ t : Finset 𝔸, Supports (↑t : Set 𝔸) x → s ⊆ t := by
  have hex : ∃ n, ∃ s : Finset 𝔸, s.card = n ∧ Supports (↑s : Set 𝔸) x := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) x
    exact ⟨_, s, rfl, hs⟩
  obtain ⟨s, hc, hs⟩ := Nat.find_spec hex
  refine ⟨s, hs, fun t ht => ?_⟩
  have hle : s.card ≤ (s ∩ t).card := hc ▸ Nat.find_min' hex ⟨s ∩ t, rfl, Supports.proof_inter hs ht⟩
  have heq : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
  exact Finset.inter_eq_left.mp heq

end Supp

end SSA.Nom
