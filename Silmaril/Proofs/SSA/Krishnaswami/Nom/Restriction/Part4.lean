module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Part3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Restriction.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

namespace Res

theorem proof_exists_perm_of_mk_eq {B B' : Finset 𝔸} {x x' : X} (h : mk B x = mk B' x')
    (F : Finset 𝔸) (hB : Disjoint B F) (hB' : Disjoint B' F) :
    ∃ π : FinPerm 𝔸, π • x = x' ∧ (∀ a ∈ F, π a = a) ∧ (∀ a ∈ supp x, a ∉ B → π a = a) ∧
      ∀ a ∈ supp x, (a ∈ B ↔ π a ∈ B') := by
  obtain ⟨π₀, h1, h2⟩ := mk_eq_mk.1 h
  let f : 𝔸 → 𝔸 := fun a => if a ∈ supp x then π₀ a else a
  have hf1 : ∀ a ∈ supp x, f a = π₀ a := fun a ha => by simp [f, ha]
  have hf2 : ∀ a, a ∉ supp x → f a = a := fun a ha => by simp [f, ha]
  have hF : ∀ a ∈ F, f a = a := by
    intro a ha
    by_cases hx : a ∈ supp x
    · rw [hf1 a hx]
      exact (h2 a hx).1 fun hb => Finset.disjoint_left.1 hB hb ha
    · exact hf2 a hx
  have hinj : Set.InjOn f (↑(supp x ∪ F) : Set 𝔸) := by
    intro a ha b hb hab
    by_cases hax : a ∈ supp x <;> by_cases hbx : b ∈ supp x
    · rw [hf1 a hax, hf1 b hbx] at hab
      exact π₀.injective hab
    · have hbF : b ∈ F := by
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hb) with h | h
        · exact (hbx h).elim
        · exact h
      rw [hf1 a hax, hf2 b hbx] at hab
      by_cases haB : a ∈ B
      · exact (Finset.disjoint_left.1 hB' ((h2 a hax).2.1 haB) (hab ▸ hbF)).elim
      · rw [(h2 a hax).1 haB] at hab
        exact hab
    · have haF : a ∈ F := by
        rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with h | h
        · exact (hax h).elim
        · exact h
      rw [hf2 a hax, hf1 b hbx] at hab
      by_cases hbB : b ∈ B
      · exact (Finset.disjoint_left.1 hB' ((h2 b hbx).2.1 hbB) (hab ▸ haF)).elim
      · rw [(h2 b hbx).1 hbB] at hab
        exact hab
    · rw [hf2 a hax, hf2 b hbx] at hab
      exact hab
  obtain ⟨π, hπ, -⟩ := exists_perm_extend (supp x ∪ F) f hinj
  have hπx : ∀ a ∈ supp x, π a = π₀ a := fun a ha => by
    rw [hπ a (Finset.mem_union_left _ ha), hf1 a ha]
  refine ⟨π, ?_, fun a ha => ?_, fun a ha hb => ?_, fun a ha => ?_⟩
  · have h1' : π₀ • x = x' := h1
    rw [← h1']
    exact smul_eq_of_eqOn_supp hπx
  · rw [hπ a (Finset.mem_union_right _ ha), hF a ha]
  · rw [hπx a ha]
    exact (h2 a ha).1 hb
  · rw [hπx a ha]
    exact (h2 a ha).2

theorem proof_supports_mk (B : Finset 𝔸) (x : X) :
    Supports ((supp x \ B : Finset 𝔸) : Set 𝔸) (mk B x) := by
  intro π hπ
  rw [smul_mk, mk_eq_mk]
  refine ⟨π⁻¹, inv_smul_smul _ _, fun a ha => ?_⟩
  rw [mem_supp_smul] at ha
  refine ⟨fun hna => ?_, mem_map_perm⟩
  have hb : π (π⁻¹ a) = π⁻¹ a :=
    hπ _ (by
      rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨ha, fun hb => hna (mem_map_perm.mpr hb)⟩)
  simpa using hb.symm

end Res

end SSA.Nom
