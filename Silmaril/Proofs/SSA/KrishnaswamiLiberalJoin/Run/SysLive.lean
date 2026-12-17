module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Run.SysLive.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysLive.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V6807f849.Sys

open _root_.SSA.Sys

section

variable {St : Type*} (S : Sys St)

variable {S}

theorem Reach.proof_live {s s' : St} (h : S.Reach s s') : (SSA.V6807f849.Sys.live S).Reach s s' := by
  exact rtg_mono (fun _ _ ht => by
    rcases ht with h | ⟨b, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, Or.inl h⟩) h

theorem Reach.proof_of_live {s s' : St} (h : (SSA.V6807f849.Sys.live S).Reach s s') : S.Reach s s' := by
  exact rtg_mono (fun _ _ ht => by
    rcases ht with h | ⟨b, h | ⟨_, h⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, h⟩
    · exact Or.inl h) h

theorem Inf.proof_live {s : St} (h : S.Inf s) : (SSA.V6807f849.Sys.live S).Inf s := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨I, hI, fun x hx => ?_⟩
  obtain ⟨s₁, s₂, hr, hm, hI'⟩ := hstep x hx
  exact ⟨s₁, s₂, (Reach.proof_live hr), Or.inl hm, hI'⟩

theorem proof_live_inf_of_seq {f : ℕ → St} (hr : ∀ i, S.Reach (f i) (f (i + 1)))
    (hm : ∀ i, ∃ j, i ≤ j ∧ ∃ s₁ s₂, S.Reach (f j) s₁ ∧ (S.step s₁ s₂ ∨ S.move s₁ true s₂) ∧
      S.Reach s₂ (f (j + 1))) :
    ∀ i, (SSA.V6807f849.Sys.live S).Inf (f i) := by
  refine Inf.of_seq_reach (fun i => (Reach.proof_live (hr i))) (fun i => ?_)
  obtain ⟨j, hij, s₁, s₂, h1, h2, h3⟩ := hm i
  refine ⟨j, hij, s₁, s₂, (Reach.proof_live h1), ?_, (Reach.proof_live h3)⟩
  rcases h2 with h2 | h2
  · exact Or.inr ⟨rfl, h2⟩
  · exact Or.inl h2

theorem proof_live_inf_seq {s : St} (h : (SSA.V6807f849.Sys.live S).Inf s) :
    ∃ f : ℕ → St, f 0 = s ∧ (∀ i, S.tr (f i) (f (i + 1))) ∧
      ∀ i, ∃ j, i ≤ j ∧ (S.step (f j) (f (j + 1)) ∨ S.move (f j) true (f (j + 1))) := by
  obtain ⟨f, h0, htr, hm⟩ := h.exists_seq
  refine ⟨f, h0, fun i => ?_, fun i => ?_⟩
  · rcases htr i with h | ⟨b, h | ⟨_, h⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, h⟩
    · exact Or.inl h
  · obtain ⟨j, hij, h | ⟨_, h⟩⟩ := hm i
    · exact ⟨j, hij, Or.inr h⟩
    · exact ⟨j, hij, Or.inl h⟩

end

end SSA.V6807f849.Sys
