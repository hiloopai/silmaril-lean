module

public import Silmaril.SSA.Refinement.Uniform.Fiber.Defs

/-!
# A forgotten atom generates unbounded names in one fiber

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W F X Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 F] [Nominal 𝔸 X] [Nominal 𝔸 Z]

variable {D : Finset 𝔸} {J : Set (X × Part 𝔸 W F)} {τ : X → Z}

namespace Proofs

omit [NomSepAlg 𝔸 W] [Nominal 𝔸 F] [Nominal 𝔸 Z] in
theorem finite_bounded (h : FiniteFibers J τ) : BoundedNames J τ := by
  classical
  intro z p
  refine ⟨(h z p).toFinset.biUnion (supp (𝔸 := 𝔸)), ?_⟩
  exact fun x hx a ha => Finset.mem_biUnion.mpr ⟨x, (h z p).mem_toFinset.mpr hx, ha⟩

theorem bounded_iff (hJ : Supports (↑D : Set 𝔸) J) (hτ : FunSupports (↑D : Set 𝔸) τ) :
    BoundedNames J τ ↔ KeepsNames D J τ := by
  constructor
  · intro h x p hx a ha
    by_contra hn
    let K := D ∪ supp (τ x) ∪ supp p
    obtain ⟨B, hB⟩ := h (τ x) p
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (K ∪ B)
    let π := FinPerm.swap a b
    have fixed : ∀ k ∈ K, π k = k := by
      intro k hk
      exact FinPerm.swap_apply_of_ne_of_ne (fun e => hn (e ▸ hk))
        (fun e => hb (Finset.mem_union_left B (e ▸ hk)))
    have hD : ∀ k ∈ D, π k = k := fun k hk =>
      fixed k (Finset.mem_union_left _ (Finset.mem_union_left _ hk))
    have hz : π • τ x = τ x := smul_eq_of_fixes_supp fun k hk =>
      fixed k (Finset.mem_union_left _ (Finset.mem_union_right _ hk))
    have hp : π • p = p := smul_eq_of_fixes_supp fun k hk =>
      fixed k (Finset.mem_union_right _ hk)
    have hs : (π • x, π • p) ∈ J := by
      rw [← hJ π hD]
      exact Set.smul_mem_smul_set hx
    rw [hp] at hs
    have hx' := hB (π • x) ⟨hs, (hτ π hD x).symm.trans hz⟩
    rw [supp_smul] at hx'
    exact hb (Finset.mem_union_right K (hx' (Finset.mem_map.mpr ⟨a, ha, FinPerm.swap_apply_left a b⟩)))
  · intro h z p
    refine ⟨D ∪ supp z ∪ supp p, ?_⟩
    rintro x ⟨hx, rfl⟩
    exact h x p hx

end Proofs

end SSA.Refinement.Uniform
