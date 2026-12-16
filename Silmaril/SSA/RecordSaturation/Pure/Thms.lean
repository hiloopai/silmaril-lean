module

public import Silmaril.SSA.AssertionFlowcharts.Nested.Thms
public import Silmaril.SSA.RecordSaturation.Thms
import Silmaril.Proofs.SSA.RecordSaturation.Pure

/-! Nested pure flowcharts at refined exits of Neel Krishnaswami's base calculus. -/

public section

namespace SSA.RecordSaturation

open Ref BaseRuleRepair
open Silmaril.SSA.AssertionFlowcharts.Nested

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l k : S.LTy} {Sg : Specs I} {E : EffAlg I}
    {L : LTyR I Γ l} {M : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}

/-- Fixed-model completeness at *any* stoup admitting both labels.
The effects must support pure control. No action contracts or region
axioms are consulted in reconstructing the equation. -/
theorem pure_complete (g : PureEffects E) (ht : Pure t) (hu : Pure u)
    (dt : Der Sg E (.lab .part L t (M.set .none)))
    (du : Der Sg E (.lab .part L u (M.set .none))) (h : AgreeLab t u M) :
    TypedEquation Sg E L t u M :=
  Proofs.pure_complete g ht hu dt du h

end SSA.RecordSaturation
