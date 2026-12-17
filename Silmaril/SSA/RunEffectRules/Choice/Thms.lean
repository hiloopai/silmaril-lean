module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.Refinement.UniformDer.Base.Thms
public import Silmaril.SSA.RunCong.Choice.Thms
public import Silmaril.SSA.RunEffects.EffectRules.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Choice

/-! Discharge the deterministic choice rule on a local upper region
using the original total-mode premise and §7 determinacy. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl
variable (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
include h0
variable {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ : Fx}

omit he hi hw hl h0 in
/-- Once the upper term promises nonblocking, only autonomous divergence
remains to be checked. Arbitrarily many marked moves are allowed. -/
theorem progress_iff (eff : Reserved.CEffReg L r P δ) (nb : δ.nb) :
    OpenTotal r P ↔ NoAutonomousDivergence r P :=
  Proofs.progress_iff eff nb

/-- A local region's total-mode typing suffices at all named starts. -/
theorem local_total (loc : r.Local) (v : (scTot T).ValidReg L r P) : OpenTotal r P :=
  Proofs.local_total he hi hw hl h0 loc v

/-- The two nonblocking premises of the syntax are unnecessary under
this sufficient condition. Equality uses validity on runs on both sides. -/
theorem choice_det (absorb : PoolRelRuns.Reg L (CTm.choice r r') r' P)
    (upper : Reserved.Reg .tot L r' P δ) (det : δ.det) (progress : r'.Local ∨ OpenTotal r' P) :
    PoolRelRuns.Reg L r r' P :=
  Proofs.choice_det he hi hw hl h0 absorb upper det progress

end SSA.RunEffects.Judgment
