module

public import Silmaril.SSA.Krishnaswami.Model.Heap.Algebra.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Heap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

namespace Heap

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_supp_eq (h : Heap 𝔸) : supp (𝔸 := 𝔸) h = h.dom ∪ h.rng := by
  refine Finset.Subset.antisymm
    (supp_subset fun _ hπ => smul_eq_self fun a ha => hπ a (Finset.mem_coe.2 ha)) ?_
  have hdom : h.dom ⊆ supp (𝔸 := 𝔸) h := fun a ha => by
    by_contra hns
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (h.dom ∪ supp (𝔸 := 𝔸) h)
    rw [Finset.mem_union, not_or] at hc
    have hfix : FinPerm.swap a c • h = h := smul_eq_of_fixes_supp fun b hb =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => hns (e ▸ hb)) (fun e => hc.2 (e ▸ hb))
    have hv : (h.val c).map (fun v => FinPerm.swap a c • v) = h.val a := by
      have := congrFun (congrArg val hfix) a
      rw [smul_val, FinPerm.swap_inv, FinPerm.swap_apply_left] at this
      exact this
    rw [val_eq_none hc.1] at hv
    exact (h.hdom a).1 ha hv.symm
  refine Finset.union_subset hdom fun b hb => ?_
  obtain ⟨a, e⟩ := mem_rng.1 hb
  have ha : a ∈ supp (𝔸 := 𝔸) h := hdom (mem_dom_of_eq_some e)
  by_contra hns
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert b (supp (𝔸 := 𝔸) h))
  rw [Finset.mem_insert, not_or] at hc
  have hfix : FinPerm.swap b c • h = h := smul_eq_of_fixes_supp fun d hd =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hns (e ▸ hd)) (fun e => hc.2 (e ▸ hd))
  have hab : a ≠ b := fun e => hns (e ▸ ha)
  have hac : a ≠ c := fun e => hc.2 (e ▸ ha)
  have := congrFun (congrArg val hfix) a
  rw [smul_val, FinPerm.swap_inv, FinPerm.swap_apply_of_ne_of_ne hab hac, e] at this
  have h2 : Val.name (FinPerm.swap b c b) = Val.name b := Option.some.inj this
  rw [FinPerm.swap_apply_left] at h2
  exact hc.1 (Val.name.inj h2)

theorem proof_w1 : NomSepAlg.W1 𝔸 (Heap 𝔸) := by
  rintro h g w ⟨hd, rfl⟩
  rw [proof_supp_eq, proof_supp_eq, proof_supp_eq, rng_union hd]
  show h.dom ∪ g.dom ∪ (h.rng ∪ g.rng) = h.dom ∪ h.rng ∪ (g.dom ∪ g.rng)
  ext a
  simp only [Finset.mem_union]
  tauto

end Heap

end SSA
