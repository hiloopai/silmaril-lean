module

public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.EqPoolRunsLaw.Defs
import Silmaril.Proofs.SSA.KrishnaswamiTotalSound.Conc.EqPoolRunsLaw

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/EqPoolRunsLaw.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

namespace SSA.Vaa55df56

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg CEffAlg CLaw
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref (CJudg CEffAlg CLaw PoolThreadLawsRuns PoolRoLawsOrder)
open _root_.SSA.Ref (PoolInnerLawsRuns poolEqAtRuns_of)
open _root_.SSA.V8360033b.Ref.CJudg (ValidT validT_scTot)
open _root_.SSA.V8360033b.SC.EqSemRuns (SatOrderIn)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- Dispatch a law to its pool equation, interpreting total premises in `Rt`. -/
theorem poolEqAtRuns_ofLawsIn {𝓔 : CEffAlg T} {Ax : CAx T} {Rt : Designated.Ref.SafeRel T}
    (hThr : PoolThreadLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hTot : PoolTotLaws T 𝓔 Rt)
    (hIn : PoolInnerLawsRuns T Ax)
    {b : Bool} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => ValidT Rt j) b L s s' P₁)
    (hv : (scRuns T).ValidReg L s P₁) (hv' : (scRuns T).ValidReg L s' P₁) :
    PoolEqAtRuns s s' P₁ :=
  Proofs.Ref.poolEqAtRuns_ofLawsIn hThr hRo hTot hIn hl hv hv'

/-- Specialize the dispatch to the original total relation. -/
theorem poolEqAtRuns_ofLaws {𝓔 : CEffAlg T} {Ax : CAx T}
    (hThr : PoolThreadLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hIn : PoolInnerLawsRuns T Ax)
    {b : Bool} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid) b L s s' P₁)
    (hv : (scRuns T).ValidReg L s P₁) (hv' : (scRuns T).ValidReg L s' P₁) :
    PoolEqAtRuns s s' P₁ :=
  Proofs.Ref.poolEqAtRuns_ofLaws hThr hRo hIn hl hv hv'

/-- Satisfaction of the laws by pool equality on runs for the selected total relation. -/
theorem satOrderIn_ofPool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlg T} {Ax : CAx T}
    {Rt : Designated.Ref.SafeRel T} (hThr : PoolThreadLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔)
    (hTot : PoolTotLaws T 𝓔 Rt) (hIn : PoolInnerLawsRuns T Ax) (b : Bool) :
    SatOrderIn (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax Rt b :=
  fun hl hv hv' => (ceqRegRuns_pool_iff hE hI hW1 hL).2
    ⟨hv, hv', poolEqAtRuns_ofLawsIn hThr hRo hTot hIn hl hv hv'⟩

end Ref
end SSA.Vaa55df56
