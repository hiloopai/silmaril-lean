module

public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/Generic/Machine/Run/SysSteps.lean
   Revision 2a6dc9b04c26ee5d743c6330178da0673a4bf605. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA

namespace Sys

variable {St : Type*} (S : Sys St)

/-- Bottom is reachable or a run can keep taking internal steps, with arbitrary intervening moves. -/
def StepsInf (s : St) : Prop :=
  ∃ I : St → Prop, I s ∧
    ∀ s, I s → ∃ s₁, S.Reach s s₁ ∧ (S.bot s₁ ∨ ∃ s₂, S.step s₁ s₂ ∧ I s₂)

end Sys

end SSA
