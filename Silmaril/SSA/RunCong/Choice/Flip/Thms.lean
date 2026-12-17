module

public import Silmaril.SSA.RunCong.Choice.Defs
import Silmaril.Proofs.SSA.RunCong.Choice.Flip

/-!
Krishnaswami’s five scheduler agreements from SC/Conc/Flip,
with run-validity premises on their base prefixes.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' u v : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- Discard a scheduler action whose result is unused. -/
theorem agreeAt_flipDiscard_runs (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAtRuns (.op I.flip.op I.flip.unit r.wk) r P :=
  RunChoice.agreeAt_flipDiscard_runs r P

/-- Choosing the same region twice is idempotent. -/
theorem agreeAt_choice_self_runs (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAtRuns (CTm.choice r r) r P :=
  RunChoice.agreeAt_choice_self_runs r P

/-- Exchange the left and right choices. -/
theorem agreeAt_flipSwap_runs (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAtRuns (CTm.choice r r') (CTm.choice r' r) P :=
  RunChoice.agreeAt_flipSwap_runs r r' P

/-- Reassociate two choices while preserving all three continuations. -/
theorem agreeAt_flipAssoc_runs (r₁ r₂ r₃ : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAtRuns (CTm.choice (CTm.choice r₁ r₂) r₃) (CTm.choice r₁ (CTm.choice r₂ r₃)) P :=
  RunChoice.agreeAt_flipAssoc_runs r₁ r₂ r₃ P

/-- Move a flip past an operation independent of its result. Swap the bound variables. -/
theorem agreeAt_flipCommute_runs (g : S.EOp) (u : Tm S .pure ξ.ctx (S.esrc g))
    (r : CTm T (S.etrg g :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (P : CAssn T Γ) :
    AgreeAtRuns (.op I.flip.op I.flip.unit (.op g u.wk r))
      (.op g u (.op I.flip.op I.flip.unit (r.ren MRen.swap9BA))) P :=
  RunChoice.agreeAt_flipCommute_runs g u r P

end Ref
end SSA.Designated
