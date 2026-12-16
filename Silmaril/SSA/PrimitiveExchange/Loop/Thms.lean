module

public import Silmaril.SSA.PrimitiveExchange.Loop.Defs
import Silmaril.Proofs.SSA.PrimitiveExchange.Loop
import Silmaril.Proofs.SSA.PrimitiveExchange.Frame

/-! Divergence and failure of framing.
New results on Neel Krishnaswami’s λ_lab. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.PrimitiveExchange

open Nom Ref SepAlg

/-- A single tick loses its right exit under the frame of balance one. -/
theorem tick_not_framed :
    ¬ LocalOutcomes.Framed model.M ((runCmd .tick).den PUnit.unit) ⟨0⟩ :=
  Proofs.tick_not_framed

/-- A nonpositive balance admits an infinite path. -/
theorem loop_infinite (w : State) (hw : w.balance ≤ 0) : model.M.Diverges (loop.den PUnit.unit) w :=
  Proofs.loop_infinite w hw

/-- From a positive balance the loop cannot diverge. -/
theorem loop_finite (w : State) (hw : 0 < w.balance) : ¬ model.M.Diverges (loop.den PUnit.unit) w :=
  Proofs.loop_finite w hw

/-- The loop can prevent the commitment from ever running. -/
theorem before_infinite : model.M.Diverges (before.den PUnit.unit) ⟨0⟩ :=
  Proofs.before_infinite

/-- Committing first rules out divergence, on every state. -/
theorem after_finite (w : State) : ¬ model.M.Diverges (after.den PUnit.unit) w :=
  Proofs.after_finite w

/-- The frame of balance one eliminates divergence at the unit state. -/
theorem loop_not_framed : ¬ LocalOutcomes.Framed model.M (loop.den PUnit.unit) ⟨0⟩ :=
  Proofs.not_framed

end SSA.PrimitiveExchange
