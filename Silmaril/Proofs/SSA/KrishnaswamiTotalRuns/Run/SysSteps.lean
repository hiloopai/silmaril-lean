module

public import Silmaril.SSA.KrishnaswamiTotalRuns.Run.SysSteps.Defs

/- Neel Krishnaswami, ssa-v2, lean/SSA/Generic/Machine/Run/SysSteps.lean
   Revision 2a6dc9b04c26ee5d743c6330178da0673a4bf605. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

namespace Sys

variable {St : Type*} {S : Sys St}

theorem StepsInf.proof_unfold {s : St} (h : S.StepsInf s) :
    ∃ s₁, S.Reach s s₁ ∧ (S.bot s₁ ∨ ∃ s₂, S.step s₁ s₂ ∧ S.StepsInf s₂) := by
  obtain ⟨I, hI, hstep⟩ := h
  obtain ⟨s₁, hr, hb | ⟨s₂, hs, hI₂⟩⟩ := hstep s hI
  · exact ⟨s₁, hr, Or.inl hb⟩
  · exact ⟨s₁, hr, Or.inr ⟨s₂, hs, I, hI₂, hstep⟩⟩

theorem Div.proof_stepsInf {s : St} (h : S.Div s) : S.StepsInf s :=
  ⟨S.Div, h, fun x hx => by
    rcases hx.unfold with hb | ⟨x', hs, hd⟩
    · exact ⟨x, Reach.refl x, Or.inl hb⟩
    · exact ⟨x, Reach.refl x, Or.inr ⟨x', hs, hd⟩⟩⟩

theorem StepsInf.proof_of_reach {s s' : St} (hr : S.Reach s s') (h : S.StepsInf s') : S.StepsInf s :=
  ⟨fun x => S.Reach x s' ∨ S.StepsInf x, Or.inl hr, fun x hx => by
    have key : ∀ y, S.StepsInf y →
        ∃ s₁, S.Reach y s₁ ∧ (S.bot s₁ ∨ ∃ s₂, S.step s₁ s₂ ∧ (S.Reach s₂ s' ∨ S.StepsInf s₂)) := by
      intro y hy
      obtain ⟨s₁, h1, hb | ⟨s₂, hs, hi⟩⟩ := hy.proof_unfold
      · exact ⟨s₁, h1, Or.inl hb⟩
      · exact ⟨s₁, h1, Or.inr ⟨s₂, hs, Or.inr hi⟩⟩
    rcases hx with hx | hx
    · obtain ⟨s₁, h1, h2⟩ := key s' h
      exact ⟨s₁, hx.trans h1, h2⟩
    · exact key x hx⟩

theorem proof_not_stepsInf {α : Type*} {r : α → α → Prop} (hwf : WellFounded r) (G : α → St → Prop)
    (hbot : ∀ a s, G a s → ¬ S.bot s)
    (hstep : ∀ a s s', G a s → S.step s s' → ∃ a', r a' a ∧ G a' s')
    (hmove : ∀ a s b s', G a s → S.move s b s' → ∃ a', Relation.ReflTransGen r a' a ∧ G a' s')
    {a : α} {s : St} (h : G a s) : ¬ S.StepsInf s := by
  have hreach : ∀ {a : α} {s s' : St}, G a s → S.Reach s s' →
      ∃ a', Relation.ReflTransGen r a' a ∧ G a' s' := by
    intro a s s' hG hr
    induction hr with
    | refl => exact ⟨a, Relation.ReflTransGen.refl, hG⟩
    | tail _ ht ih =>
      obtain ⟨a₁, ha₁, hG₁⟩ := ih
      rcases ht with hs | ⟨b, hm⟩
      · obtain ⟨a₂, ha₂, hG₂⟩ := hstep _ _ _ hG₁ hs
        exact ⟨a₂, Relation.ReflTransGen.head ha₂ ha₁, hG₂⟩
      · obtain ⟨a₂, ha₂, hG₂⟩ := hmove _ _ _ _ hG₁ hm
        exact ⟨a₂, ha₂.trans ha₁, hG₂⟩
  induction a using hwf.transGen.induction generalizing s with
  | _ a ih =>
    intro hinf
    obtain ⟨s₁, hr, hb | ⟨s₂, hs, hi⟩⟩ := hinf.proof_unfold
    · obtain ⟨a₁, -, hG₁⟩ := hreach h hr
      exact hbot a₁ s₁ hG₁ hb
    · obtain ⟨a₁, ha₁, hG₁⟩ := hreach h hr
      obtain ⟨a₂, ha₂, hG₂⟩ := hstep _ _ _ hG₁ hs
      exact ih a₂ (Relation.TransGen.head' ha₂ ha₁) hG₂ hi

end Sys

end SSA
