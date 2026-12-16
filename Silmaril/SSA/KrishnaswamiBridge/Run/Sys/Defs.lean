module

public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/Sys.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA

namespace Sys

variable {St : Type*} (S : Sys St)

/-- The state `s` is dead: no thread is at `⊥`, and there is no step and no move
(refinement.md 4.1). -/
def Dead (s : St) : Prop := ¬ S.bot s ∧ ∀ s', ¬ S.tr s s'

end Sys

end SSA
