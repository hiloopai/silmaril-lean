module

public import Silmaril.Logic.Milawa.Defs
import Silmaril.Proofs.Logic.Milawa.Soundness

public section

namespace Silmaril.Milawa

/-- The checker establishes validity in every interpretation satisfying its input context. -/
theorem Appeal.check_sound {interpret : Interpretation} {ctx : Context} {appeal : Appeal}
    (valid : ctx.Valid interpret) (accepted : appeal.check ctx = true) :
    appeal.conclusion.Valid interpret :=
  Proofs.check_sound valid appeal accepted

/-- VERIFY establishes the announced statement and preserves validity of the theorem context. -/
theorem VerifyEvent.apply_sound {interpret : Interpretation} {ctx next : Context} {event : VerifyEvent}
    (valid : ctx.Valid interpret) (accepted : event.apply ctx = some next) :
    event.statement.Valid interpret ∧ next.Valid interpret :=
  Proofs.verify_sound valid accepted

/-- The three source axioms used by the replay hold in the object semantics. -/
theorem prefixContext_valid (interpret : Interpretation) : prefixContext.Valid interpret :=
  Proofs.prefixContext_valid interpret

end Silmaril.Milawa
