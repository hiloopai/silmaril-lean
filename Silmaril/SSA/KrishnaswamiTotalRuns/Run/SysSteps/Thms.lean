module

public import Silmaril.SSA.KrishnaswamiTotalRuns.Run.SysSteps.Defs
import Silmaril.Proofs.SSA.KrishnaswamiTotalRuns.Run.SysSteps

/- Neel Krishnaswami, ssa-v2, lean/SSA/Generic/Machine/Run/SysSteps.lean
   Revision 2a6dc9b04c26ee5d743c6330178da0673a4bf605. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

namespace Sys

variable {St : Type*} {S : Sys St}

/-- Expose a finite prefix and either bottom or the next internal step. -/
theorem StepsInf.unfold {s : St} (h : S.StepsInf s) :
    ∃ s₁, S.Reach s s₁ ∧ (S.bot s₁ ∨ ∃ s₂, S.step s₁ s₂ ∧ S.StepsInf s₂) :=
  StepsInf.proof_unfold h

/-- Autonomous divergence satisfies the combined test. -/
theorem Div.stepsInf {s : St} (h : S.Div s) : S.StepsInf s :=
  Div.proof_stepsInf h

/-- A finite prefix preserves a witness of the combined test. -/
theorem StepsInf.of_reach {s s' : St} (hr : S.Reach s s') (h : S.StepsInf s') : S.StepsInf s :=
  StepsInf.proof_of_reach hr h

/-- Exclude both failures with a well-founded rank. Internal steps decrease it strictly.
Observer moves may preserve it or decrease it in the reflexive transitive closure. -/
theorem not_stepsInf {α : Type*} {r : α → α → Prop} (hwf : WellFounded r) (G : α → St → Prop)
    (hbot : ∀ a s, G a s → ¬ S.bot s)
    (hstep : ∀ a s s', G a s → S.step s s' → ∃ a', r a' a ∧ G a' s')
    (hmove : ∀ a s b s', G a s → S.move s b s' → ∃ a', Relation.ReflTransGen r a' a ∧ G a' s')
    {a : α} {s : St} (h : G a s) : ¬ S.StepsInf s :=
  proof_not_stepsInf hwf G hbot hstep hmove h

end Sys

end SSA
