module

public import Silmaril.SSA.KrishnaswamiSoundRuns.RA.SafetyInstRuns.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSoundRuns.RA.SafetyInstOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInstOrder.lean
   Revision 91606423ed9193770e48350c67aa21fd6071f21c.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Specialize to RA safety with SC run effects and equality, excluding read-only invariance. -/
theorem CDerOn.sound_ra_order (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hDS : DetSeq T) (hDF : DetLoop T)
    (hLaw : ∀ b, Rl b .law → (E b).SatOrder 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → (E b).DetSoundOrder) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, ¬ Rl b .roInv)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemInOrder (Specified.Ref.raSafety R hSg) E :=
  CDerOn.proof_sr_sound_ra_order R E hSg h𝓔 hnb hDS hDF hLaw hLe hDet hU hUN hRo h

/-- Extract RA safety for typing judgments only. -/
theorem CDerOn.rsafe_ty_order (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hDS : DetSeq T) (hDF : DetLoop T)
    (hLaw : ∀ b, Rl b .law → (E b).SatOrder 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → (E b).DetSoundOrder) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, ¬ Rl b .roInv)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : CDerOn Sg.lift 𝓔 Ax Rl j) : CJudg.RSafe R j :=
  CDerOn.proof_sr_rsafe_ty_order R E hSg h𝓔 hnb hDS hDF hLaw hLe hDet hU hUN hRo hj h

end Ref

namespace RAV

open _root_.SSA.RAV _root_.SSA.Designated.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open _root_.SSA.RunOrder.Ref

/-- Instantiate RA over the standard heap, discharging the machine and specification premises. -/
theorem sound_ra_order_std {𝓔 : CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)}
    (E : Bool → EqSemRuns (Designated.SC.Std.thr 𝔸)) {Rl : Bool → CRuleD16 → Prop}
    (h𝓔 : 𝓔.ActValid) (hDS : DetSeq (Designated.SC.Std.thr 𝔸)) (hDF : DetLoop (Designated.SC.Std.thr 𝔸))
    (hLaw : ∀ b, Rl b .law → (E b).SatOrder 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → (E b).DetSoundOrder) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, ¬ Rl b .roInv)
    {j : CJudg (Designated.SC.Std.thr 𝔸) 𝓔} (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl j) :
    j.SemInOrder (Specified.Ref.raSafety (overT 𝔸) Designated.SC.Std.specs_valid) E :=
  Ref.CDerOn.sound_ra_order (overT 𝔸) E Designated.SC.Std.specs_valid h𝓔 Designated.SC.Std.not_blocked
    hDS hDF hLaw hLe hDet
    hU hUN hRo h

end RAV

end SSA.RunOrder

namespace SSA.Ref.CDerOn
export _root_.SSA.RunOrder.Ref.CDerOn (sound_ra_order rsafe_ty_order)
end SSA.Ref.CDerOn

namespace SSA.RAV
export _root_.SSA.RunOrder.RAV (sound_ra_order_std)
end SSA.RAV
