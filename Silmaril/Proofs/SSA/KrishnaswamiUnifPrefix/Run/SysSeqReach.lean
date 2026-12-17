module

public import Silmaril.SSA.KrishnaswamiSysSeq.Run.SysSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysSeqReach.lean
   Revision dc3d317947fdbd82d63c40be66322a379f4c297c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

namespace Sys

variable {St : Type*} {S : Sys St}

theorem Inf.proof_of_seq_reach {f : ℕ → St} (hr : ∀ i, S.Reach (f i) (f (i + 1)))
    (hm : ∀ i, ∃ j, i ≤ j ∧ ∃ s₁ s₂, S.Reach (f j) s₁ ∧ S.move s₁ true s₂ ∧ S.Reach s₂ (f (j + 1))) :
    ∀ i, S.Inf (f i) := by
  have hreach : ∀ i k, S.Reach (f i) (f (i + k)) := by
    intro i k
    induction k with
    | zero => exact Reach.refl _
    | succ k ih => exact ih.trans (hr (i + k))
  intro i
  refine ⟨fun x => ∃ i, S.Reach x (f i), ⟨i, Reach.refl _⟩, ?_⟩
  rintro x ⟨i, hx⟩
  obtain ⟨j, hij, s₁, s₂, h1, h2, h3⟩ := hm i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact ⟨s₁, s₂, (hx.trans (hreach i k)).trans h1, h2, i + k + 1, h3⟩

end Sys

end SSA
