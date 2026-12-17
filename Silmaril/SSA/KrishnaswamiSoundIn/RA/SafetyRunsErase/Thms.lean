module

public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.RA.SafetyRunsErase.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSoundIn.RA.SafetyRunsErase

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/SafetyRunsErase.lean` at
`8360033b656a3b51a45fcdc93550dac5f49a034f`.
See the [total-mode guide](../../../../../docs/ssa/ssa-v2/krishnaswami-sound-in.md).
-/

@[expose] public section

namespace SSA.V8360033b

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg CEffAlg CLaw
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- RA soundness through erasure to runs. Partial read-only invariance is available. -/
theorem CDerOn.sound_ra (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : Va743ddf4.Ref.CDerOn Sg.lift 𝓔 Ax Rl j) :
    j.SemIn (V63e9a0d7.Ref.raRunsSafety R hSg) E :=
  Proofs.CDerOn.sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN h

end Ref
end SSA.V8360033b
