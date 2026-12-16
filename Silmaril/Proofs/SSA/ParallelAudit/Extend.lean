module

public import Silmaril.SSA.ParallelAudit.Extend.Defs
import Silmaril.SSA.Krishnaswami.Par.ChSound.Thms

/-! New proofs of the extension claim in **Neel Krishnaswami**'s
`lab-assertions-par.md` §10.1. -/

public section

namespace SSA.ExecGhost.ParallelProofs

open Nom Machine

variable {𝔸 W : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem choice_progress (h : ∀ a w, M.step a w ≠ some ∅) :
    ∀ a w, (choiceMachine M).step a w ≠ some ∅ := by
  rintro ⟨k, v⟩ w
  cases k with
  | inl k => exact h ⟨k, v⟩ w
  | inr k =>
    intro e
    have he := Option.some.inj e
    exact Set.Nonempty.ne_empty (Set.range_nonempty _) he

theorem choice_noInvent (h : M.NoInvent) : (choiceMachine M).NoInvent := by
  rintro ⟨k, v⟩ w O st o ho
  cases k with
  | inl k =>
    have e := h ⟨k, v⟩ w O st o ho
    rw [ActSig.supp_act] at e ⊢
    exact e
  | inr k =>
    cases k; cases v
    obtain rfl := Option.some.inj st
    obtain ⟨b, rfl⟩ := ho
    refine (Res.supp_mk_subset ∅ _).trans (Finset.sdiff_subset.trans ?_)
    exact ((choiceSched M).supp_res_subset b w).trans Finset.subset_union_right

theorem choice_localAct (h : ∀ a, M.LocalAct a) : ∀ a, (choiceMachine M).LocalAct a := by
  rintro ⟨k, v⟩
  cases k with
  | inr k => cases k; cases v; exact (choiceSched M).localAct
  | inl k =>
    obtain ⟨hs, hf, hm⟩ := h ⟨k, v⟩
    refine ⟨hs, ?_, ?_⟩
    · rw [ActSig.supp_act] at hf ⊢
      exact hf
    · rw [ActSig.supp_act] at hm ⊢
      exact hm

end SSA.ExecGhost.ParallelProofs
