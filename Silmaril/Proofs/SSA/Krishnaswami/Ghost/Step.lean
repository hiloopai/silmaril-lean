module

public import Silmaril.SSA.Krishnaswami.Ghost.Step.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Step.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

theorem proof_inhaleSet_smul (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)}
    (h : o ∈ inhaleSet 𝓟 w) : π • o ∈ inhaleSet (π • 𝓟) (π • w) := by
  obtain ⟨a, p, wp, hp, hj, hd, rfl⟩ := h
  have e : supp (π • a, π • p) \ supp (π • 𝓟) = (supp (a, p) \ supp 𝓟).map π.toEmbedding := by
    rw [show (π • a, π • p) = π • (a, p) from rfl, supp_smul, supp_smul, Finset.map_sdiff_perm]
  refine ⟨π • a, π • p, π • wp, Fam.mem_smul_sat.2 hp, NomSepAlg.join_smul π hj, ?_, ?_⟩
  · rw [e, supp_smul]
    exact (Finset.disjoint_map _).2 hd
  · rw [Res.smul_mk, e]
    rfl

theorem proof_exhaleSet_smul (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)}
    (h : o ∈ exhaleSet 𝓟 w) : π • o ∈ exhaleSet (π • 𝓟) (π • w) := by
  obtain ⟨a, w', p, hj, hp, rfl⟩ := h
  refine ⟨π • a, π • w', π • p, NomSepAlg.join_smul π hj, Fam.mem_smul_sat.2 hp, ?_⟩
  rw [supp_smul, supp_smul, supp_smul, ← Finset.map_union, ← Finset.map_sdiff_perm]
  rfl

theorem proof_observeSet_smul (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)}
    (h : o ∈ observeSet 𝓟 w) : π • o ∈ observeSet (π • 𝓟) (π • w) := by
  obtain ⟨a, w', p, hj, hp, rfl⟩ := h
  refine ⟨π • a, π • w', π • p, NomSepAlg.join_smul π hj, Fam.mem_smul_sat.2 hp, ?_⟩
  rw [supp_smul, supp_smul, supp_smul, ← Finset.map_union, ← Finset.map_sdiff_perm]
  rfl

theorem proof_newSet_smul (π : FinPerm 𝔸) {w : W} {o : Res 𝔸 (𝔸 × W)} (h : o ∈ newSet w) :
    π • o ∈ newSet (π • w) := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨π l, ?_, ?_⟩
  · rw [mem_supp_smul, FinPerm.inv_apply_self]
    exact hl
  · rw [Res.smul_mk, Finset.map_singleton]
    rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_image_smul_eq {α β : Type*} [MulAction (FinPerm 𝔸) α] [MulAction (FinPerm 𝔸) β]
    (F : α → Set β) (h : ∀ (π : FinPerm 𝔸) x o, o ∈ F x → π • o ∈ F (π • x)) (π : FinPerm 𝔸)
    (x : α) : (π • ·) '' F x = F (π • x) := by
  ext o
  constructor
  · rintro ⟨o', ho', rfl⟩
    exact h π x o' ho'
  · intro ho
    refine ⟨π⁻¹ • o, ?_, smul_inv_smul π o⟩
    have := h π⁻¹ (π • x) o ho
    rwa [inv_smul_smul] at this

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_orFault_image {β γ : Type*} (f : β → γ) (O : Set β) :
    orFault (f '' O) = (orFault O).map fun O => f '' O := by
  unfold orFault
  by_cases h : O = ∅
  · simp [h]
  · have h' : f '' O ≠ ∅ := by simpa using h
    simp [h, h']

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_orFault_eq_some {β : Type*} {O O' : Set β} (h : orFault O = some O') : O = O' := by
  unfold orFault at h
  by_cases h0 : O = ∅
  · simp [h0] at h
  · simpa [h0] using h

theorem proof_inhaleSet_supp {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)} (h : o ∈ inhaleSet 𝓟 w) :
    supp (𝔸 := 𝔸) o ⊆ supp 𝓟 ∪ supp w := by
  obtain ⟨a, p, wp, hp, hj, hd, rfl⟩ := h
  have h3 := supp_join_subset (𝔸 := 𝔸) hj
  intro x hx
  have h3x := @h3 x
  rw [Res.supp_mk] at hx
  simp only [Finset.mem_sdiff, Finset.mem_union, supp_prod] at hx h3x ⊢
  tauto

theorem proof_exhaleSet_supp (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)}
    (h : o ∈ exhaleSet 𝓟 w) : supp (𝔸 := 𝔸) o ⊆ supp 𝓟 ∪ supp w := by
  obtain ⟨a, w', p, hj, hp, rfl⟩ := h
  have h3 := hW1 _ _ _ hj
  intro x hx
  rw [Res.supp_mk] at hx
  rw [h3] at hx ⊢
  simp only [Finset.mem_sdiff, Finset.mem_union, supp_prod] at hx ⊢
  tauto

theorem proof_observeSet_supp {𝓟 : Fam 𝔸 A W} {w : W} {o : Res 𝔸 (A × W)} (h : o ∈ observeSet 𝓟 w) :
    supp (𝔸 := 𝔸) o ⊆ supp 𝓟 ∪ supp w := by
  obtain ⟨a, w', p, hj, hp, rfl⟩ := h
  intro x hx
  rw [Res.supp_mk] at hx
  simp only [Finset.mem_sdiff, Finset.mem_union, supp_prod] at hx ⊢
  tauto

theorem proof_newSet_supp {w : W} {o : Res 𝔸 (𝔸 × W)} (h : o ∈ newSet w) :
    supp (𝔸 := 𝔸) o ⊆ supp w := by
  obtain ⟨l, hl, rfl⟩ := h
  intro x hx
  rw [Res.supp_mk, supp_prod, supp_name] at hx
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hx
  tauto

end Sets

theorem ActSig.proof_supp_act {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    [∀ k, Nominal 𝔸 (S.Arg k)] (a : S.Act) : supp (𝔸 := 𝔸) a = supp a.arg := by
  apply Finset.Subset.antisymm
  · exact supp_subset fun π hπ => ActSig.Act.ext rfl (heq_of_eq (smul_eq_of_fixes_supp hπ))
  · refine supp_subset fun π hπ => ?_
    have h : π • a = a := smul_eq_of_fixes_supp hπ
    obtain ⟨k, v⟩ := a
    have h' : (⟨k, π • v⟩ : S.Act) = ⟨k, v⟩ := h
    simpa using h'

end SSA
