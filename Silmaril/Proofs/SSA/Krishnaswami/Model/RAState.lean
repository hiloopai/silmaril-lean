module

public import Silmaril.SSA.Krishnaswami.Model.RAState.Store.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAState.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.RA

open Nom SepAlg

namespace Store

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

theorem proof_join_val {h g w : Store 𝔸 𝕍} (hj : Join h g w) {a : 𝔸} {c : Cell 𝔸 𝕍}
    (e : h.val a = some c) : w.val a = some c := by
  obtain ⟨_, rfl⟩ := hj
  rw [union_val, e]
  rfl

theorem proof_join_put {h g w : Store 𝔸 𝕍} (hj : Join h g w) {a : 𝔸} (ha : g.val a = none)
    (o : Option (Cell 𝔸 𝕍)) : Join (h.put a o) g (w.put a o) := by
  obtain ⟨hd, rfl⟩ := hj
  refine ⟨fun x => ?_, ext_val (funext fun x => ?_)⟩
  · by_cases e : x = a
    · exact Or.inr (e ▸ ha)
    · rw [put_val_ne _ _ e]
      exact hd x
  · rw [put_val, union_val, union_val, put_val]
    by_cases e : x = a
    · rw [ifp e, ifp e, e, ha]
      cases o <;> rfl
    · rw [ifn e, ifn e]

variable [Infinite 𝔸]

theorem proof_val_ne_none_mem_supp (w : Store 𝔸 𝕍) {a : 𝔸} (ha : w.val a ≠ none) : a ∈ supp w := by
  by_contra hns
  obtain ⟨s, hs⟩ := w.fin
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (s ∪ supp (𝔸 := 𝔸) w)
  rw [Finset.mem_union, not_or] at hc
  have hfix : FinPerm.swap a c • w = w := smul_eq_of_fixes_supp fun b hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hns (e ▸ hb)) (fun e => hc.2 (e ▸ hb))
  have hv : FinPerm.swap a c • w.val a = w.val c := by
    have := congrFun (congrArg val hfix) c
    rw [smul_val, FinPerm.swap_inv, FinPerm.swap_apply_right] at this
    exact this
  have hcn : w.val c = none := by
    by_contra h
    exact hc.1 (hs c h)
  rw [hcn] at hv
  cases e : w.val a with
  | none => exact ha e
  | some x =>
    rw [e, Option.smul_some] at hv
    cases hv

theorem proof_mem_supp_of_val {w : Store 𝔸 𝕍} {a : 𝔸} {c : Cell 𝔸 𝕍} (e : w.val a = some c) :
    a ∈ supp (𝔸 := 𝔸) w :=
  proof_val_ne_none_mem_supp w (by rw [e]; exact Option.some_ne_none c)

theorem proof_smul_val_fix {π : FinPerm 𝔸} {w : Store 𝔸 𝕍} (hπ : ∀ n ∈ supp w, π n = n) {a : 𝔸}
    {c : Cell 𝔸 𝕍} (e : w.val a = some c) : π • c = c := by
  have hw : π • w = w := smul_eq_of_fixes_supp hπ
  have h1 := congrFun (congrArg val hw) a
  rw [smul_val, inv_fix (hπ a (proof_mem_supp_of_val e)), e] at h1
  exact Option.some.inj h1

theorem proof_supp_le_left {h g w : Store 𝔸 𝕍} (hj : Join h g w) : supp (𝔸 := 𝔸) h ⊆ supp w := by
  refine supp_subset fun π hπ => ?_
  have hπ' : ∀ n ∈ supp w, π n = n := fun n hn => hπ n (Finset.mem_coe.2 hn)
  have hw : π • w = w := smul_eq_of_fixes_supp hπ'
  refine ext_val (funext fun a => ?_)
  rw [smul_val]
  cases e : h.val a with
  | none =>
    cases e' : h.val (π⁻¹ a) with
    | none => rfl
    | some c =>
      have e1 := hπ' _ (proof_mem_supp_of_val (proof_join_val hj e'))
      rw [FinPerm.apply_inv_self] at e1
      rw [← e1, e] at e'
      cases e'
  | some c =>
    have hm := proof_mem_supp_of_val (proof_join_val hj e)
    rw [inv_fix (hπ' a hm), e, Option.smul_some, proof_smul_val_fix hπ' (proof_join_val hj e)]

theorem proof_w1 : NomSepAlg.W1 𝔸 (Store 𝔸 𝕍) := by
  intro h g w hj
  refine Finset.Subset.antisymm ?_
    (Finset.union_subset (proof_supp_le_left hj) (proof_supp_le_left (join_comm hj)))
  obtain ⟨_, rfl⟩ := hj
  refine supp_subset fun π hπ => ?_
  have h1 : π • h = h := smul_eq_of_fixes_supp fun a ha =>
    hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ ha))
  have h2 : π • g = g := smul_eq_of_fixes_supp fun a ha =>
    hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ ha))
  rw [smul_union, h1, h2]

end Store

end SSA.RA
