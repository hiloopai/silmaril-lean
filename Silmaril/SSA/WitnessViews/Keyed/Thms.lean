module

public import Silmaril.SSA.WitnessViews.Defs
public import Silmaril.SSA.HandlerChains.Defs
import Silmaril.Proofs.SSA.WitnessViews.Keyed

/-! # Using Neel Krishnaswami's label equation at an observed key

Independent result for *ssa-v2*, base §4.11. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.WitnessViews
open Ref SSA.Std HeapTypicality BaseRuleRepair RecordSaturation HandlerChains
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}
    {P : Assn (model N) (A :: Y :: Γ)} {l : sig.LTy} {L : LTyR (model N) Γ l}
    {t u : RTm (model N) Γ l (.lab (.arr A))} {φ : Fx}

/-- When the witness itself is a reversible key, the premise can use
any additional region equations. The proof calls the wrapped handler
on the witness variable in its original context. -/
theorem exactKey (T : Specs (model N)) (f : Reads P) (g : Reads (WitnessPackets.swap P))
    (d : TypedEquation (extended T) (effects N) L.wk t.wk u.wk (.arr A P φ)) :
    TypedEquation (extended T) (effects N) L t u (.arr A (hidden P) φ) :=
  Proofs.exactKey T f g d

end SSA.WitnessViews
