module

public import Silmaril.SSA.KrishnaswamiDec16.RA.View.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/View.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom

namespace RA

namespace View

variable {𝔸 : Type}

variable [DecidableEq 𝔸]

theorem proof_le_set {V : View 𝔸} {l : 𝔸} {t : ℕ} (h : V.ts l ≤ t) : V ≤ V.set l t := fun a => by
  by_cases e : a = l
  · rw [e, set_ts_self]
    exact h
  · rw [set_ts_ne V t e]

theorem proof_set_le_set {V V' : View 𝔸} (h : V ≤ V') (l : 𝔸) (t : ℕ) : V.set l t ≤ V'.set l t :=
  fun a => by
    by_cases e : a = l
    · rw [e, set_ts_self, set_ts_self]
    · rw [set_ts_ne V t e, set_ts_ne V' t e]
      exact h a

variable [Infinite 𝔸]

theorem proof_mem_supp {V : View 𝔸} {a : 𝔸} : a ∈ supp (𝔸 := 𝔸) V ↔ V.ts a ≠ 0 := by
  constructor
  · intro ha
    classical
    obtain ⟨s, hs⟩ := V.fin
    have hsub : supp (𝔸 := 𝔸) V ⊆ s.filter fun b => V.ts b ≠ 0 :=
      supp_subset fun π hπ => smul_eq_self (s := s.filter fun b => V.ts b ≠ 0)
        (fun b hb => Finset.mem_filter.2 ⟨hs b hb, hb⟩) fun b hb => hπ b (Finset.mem_coe.2 hb)
    exact (Finset.mem_filter.1 (hsub ha)).2
  · intro ha
    by_contra hns
    obtain ⟨s, hs⟩ := V.fin
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (s ∪ supp (𝔸 := 𝔸) V)
    rw [Finset.mem_union, not_or] at hc
    have hfix : FinPerm.swap a c • V = V := smul_eq_of_fixes_supp fun b hb =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => hns (e ▸ hb)) (fun e => hc.2 (e ▸ hb))
    have hv : V.ts a = V.ts c := by
      have := congrFun (congrArg View.ts hfix) c
      rw [smul_ts, FinPerm.swap_inv, FinPerm.swap_apply_right] at this
      exact this
    exact hc.1 (hs c (hv ▸ ha))

theorem proof_supp_set_subset (V : View 𝔸) (l : 𝔸) (t : ℕ) :
    supp (𝔸 := 𝔸) (V.set l t) ⊆ insert l (supp V) := fun a ha => by
  rw [proof_mem_supp] at ha
  by_cases e : a = l
  · rw [e]
    exact Finset.mem_insert_self _ _
  · rw [set_ts_ne V t e] at ha
    exact Finset.mem_insert_of_mem (proof_mem_supp.2 ha)

theorem proof_supp_subset_set (V : View 𝔸) (l : 𝔸) (t : ℕ) :
    supp (𝔸 := 𝔸) V ⊆ insert l (supp (V.set l t)) := fun a ha => by
  rw [proof_mem_supp] at ha
  by_cases e : a = l
  · rw [e]
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (proof_mem_supp.2 ?_)
    rw [set_ts_ne V t e]
    exact ha

theorem proof_supp_sup_subset (V V' : View 𝔸) : supp (𝔸 := 𝔸) (V ⊔ V') ⊆ supp V ∪ supp V' :=
  fun a ha => by
    rw [proof_mem_supp, sup_ts] at ha
    rw [Finset.mem_union, proof_mem_supp, proof_mem_supp]
    by_contra h
    rw [not_or, not_not, not_not] at h
    rw [h.1, h.2] at ha
    exact ha rfl

end View

end RA

end SSA
