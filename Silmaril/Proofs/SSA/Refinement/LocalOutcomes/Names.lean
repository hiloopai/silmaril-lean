module

public import Silmaril.SSA.Refinement.LocalOutcomes.Defs
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Base

/-! Independence of the known set under W1. Rename a representative
while fixing the *outcome*, so no law of the machine is required.
Compare **Neel Krishnaswami**'s SafeDNames and refinement §4.11. -/

public section

universe u

namespace SSA.Pool.LocalOutcomes.Proofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {p g z : Part 𝔸 W Fml}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

variable {a : S.Act} {h : W}

theorem actionFault_iff_empty (hw : NomSepAlg.W1 𝔸 W) :
    ActionFault M D a h ↔ ActionFault M ∅ a h := by
  constructor
  · rintro ⟨g, w, j, bad | ⟨B, b, v, st, _, hn⟩⟩
    · exact ⟨g, w, j, .inl bad⟩
    · exact ⟨g, w, j, .inr ⟨B, b, v, st, Finset.disjoint_empty_right _, hn⟩⟩
  rintro ⟨g, w, j, bad | ⟨B, b, v, ⟨O, st, mem, sub, dis⟩, _, hn⟩⟩
  · exact ⟨g, w, j, .inl bad⟩
  let o := Res.mk B (b, v)
  have ho : Disjoint B (supp o) := by
    rw [show o = Res.mk B (b, v) from rfl, Res.supp_mk]
    exact Finset.sdiff_disjoint.symm
  obtain ⟨π, fixed, fresh⟩ := exists_fresh_perm B (supp o ∪ supp w) (D ∪ supp w)
    (Finset.disjoint_union_right.mpr ⟨ho, dis⟩)
  have same : π • o = o := smul_eq_of_fixes_supp fun x hx => fixed x (Finset.mem_union_left _ hx)
  have inv : π⁻¹ • g = g := smul_eq_of_fixes_supp fun x hx =>
    FinPerm.inv_apply_of_fixes (fixed x (Finset.mem_union_right _ (by
      rw [hw _ _ _ j]
      exact Finset.mem_union_right _ hx)))
  have mem' : Res.mk (B.map π.toEmbedding) (π • b, π • v) ∈ O := by
    change π • o ∈ O
    rwa [same]
  have sub' : (B.map π.toEmbedding) ⊆ supp (π • b, π • v) := by
    change _ ⊆ supp (π • (b, v))
    rw [← map_supp]
    exact Finset.map_subset_map.mpr sub
  refine ⟨g, w, j, .inr ⟨_, _, _, ⟨O, st, mem', sub', fresh.mono_right Finset.subset_union_right⟩,
    fresh.mono_right Finset.subset_union_left, ?_⟩⟩
  rintro ⟨h', post⟩
  have back := NomSepAlg.join_smul π⁻¹ post
  rw [inv, inv_smul_smul] at back
  exact hn ⟨_, back⟩

theorem actionFault_iff_of_w1_pers [∀ k, Nominal 𝔸 (S.Arg k)]
    (hw : NomSepAlg.W1 𝔸 W) (hp : M.PersAct a) :
    ActionFault M D a h ↔ M.step a h = none := by
  rw [actionFault_iff_empty hw, ← actionFault_iff_empty (D := supp a) hw]
  exact actionFault_iff_of_pers hp (Finset.Subset.refl _)

end SSA.Pool.LocalOutcomes.Proofs
