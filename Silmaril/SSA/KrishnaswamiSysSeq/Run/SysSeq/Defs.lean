module

public import Silmaril.SSA.KrishnaswamiBridge.Run.Sys.Thms
public import Mathlib.Logic.Function.Iterate

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysSeq.lean
   Revision 25ea548207a0332595ca5f20451eb4aef9db2073. See NOTICES/KrishnaswamiSSA. -/

/-! # Distance to a marked move with an infinite continuation -/

@[expose] public section

namespace SSA.Sys

variable {St : Type*} (S : Sys St)

/-- From `x` the system comes in exactly `n` transitions to a state with a marked move into a state from
which it has a run with infinitely many marked moves. -/
def Near : ℕ → St → Prop
  | 0, x => ∃ s₂, S.move x true s₂ ∧ S.Inf s₂
  | n + 1, x => ∃ x', S.tr x x' ∧ Near n x'

end SSA.Sys
