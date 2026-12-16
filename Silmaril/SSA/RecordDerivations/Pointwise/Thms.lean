module

public import Silmaril.SSA.RecordDerivations.Pointwise.Defs
import Silmaril.Proofs.SSA.RecordDerivations.Delay

/-! # The scope of a pointwise induction on Neel Krishnaswami's label equations -/

public section
namespace SSA.RecordDerivations
open SSA.Std Ref BaseStructure BasePreservation Escape Abstraction
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
    {L : LTyR (model N) Γ l} {A : sig.Ty} {φ : Fx}

/-- Invert a lambda equation derived through record operations and arbitrary transitivity. -/
theorem reflect_record {P : Assn (model N) (A :: Γ)} {r s : RTm (model N) (A :: Γ) l .reg}
    (d : Outer RecordRule (.eqLab L (.lam r) (.lam s) (.arr A P φ))) :
    Proven (.eqReg L.wk r s P) :=
  Proofs.reflect_record d

/-- One stoup congruence, one lambda congruence and reflexivity suffice. -/
theorem suspend {P : Assn (model N) Γ} {r s : RTm (model N) Γ l .reg} (d : Proven (.eqReg L r s P)) :
    Outer Suspend (.eqLab L (delay Addr r) (delay Addr s) (.arr Addr P.wk .none)) :=
  Proofs.suspend d

/-- Extending the pointwise argument even to this one use of stoup composition
is equivalent to global S2. This necessity concerns the pointwise proof strategy
and does not follow here from the final meet or hiding judgement. -/
theorem pointwise_delay_iff :
    PointwiseDelay N ↔ (∀ (i : Site.J N) A, Proven i → Proven (wk A i)) :=
  Proofs.pointwise_delay_iff

end SSA.RecordDerivations
