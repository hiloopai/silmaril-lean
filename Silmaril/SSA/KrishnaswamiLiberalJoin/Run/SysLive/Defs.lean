module

public import Silmaril.SSA.KrishnaswamiUnifPrefix.Run.SysSeqReach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysLive.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V6807f849.Sys

open _root_.SSA.Sys

section

variable {St : Type*} (S : Sys St)

/-- **The system in which steps count**: every step of `S` is a marked move too. -/
def live : Sys St where
  step := S.step
  move s acc s' := S.move s acc s' ∨ (acc = true ∧ S.step s s')
  bot := S.bot

end

end SSA.V6807f849.Sys
