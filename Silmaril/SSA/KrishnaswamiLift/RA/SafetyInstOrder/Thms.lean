module

public import Silmaril.SSA.KrishnaswamiStep2.RA.SafetyInstOrder.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInstOrder.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea

open Designated Designated.SC
open Designated.Ref hiding CEffAlg CJudg
open _root_.SSA.Ref (CRuleD16)
open Vff77e904.Ref (CEffAlg CJudg)
open V60339516.Ref (CDerOn)
open Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Soundness with threadwise RA safety and effects on the order, excluding read-only invariance. -/
theorem CDerOn.sound_ra_byThread (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, ¬ Rl b .roInv)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (Specified.Ref.raSafety R hSg) E :=
  Vff77e904.Ref.CDerOn.sound_ra_byThread R E hSg h𝓔 hnb hLaw hLe hDet hU hUN hRo h.toPrevious

/-- Extract RA safety for a typing from soundness with effects on the order. -/
theorem CDerOn.rsafe_ty_byThread (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, ¬ Rl b .roInv)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : CDerOn Sg.lift 𝓔 Ax Rl j) : Vff77e904.Ref.CJudg.RSafe R j :=
  Vff77e904.Ref.CDerOn.rsafe_ty_byThread R E hSg h𝓔 hnb hLaw hLe hDet hU hUN hRo hj h.toPrevious

end Ref

namespace RAV

open Designated.SC.Std (thr specs model)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Threadwise RA soundness with effects on the order at the standard heap. -/
theorem sound_ra_std_byThread {𝓔 : CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)}
    (E : Bool → EqSemRuns (thr 𝔸)) {Rl : Bool → CRuleD16 → Prop}
    (h𝓔 : 𝓔.ActValid)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, ¬ Rl b .roInv)
    {j : CJudg (thr 𝔸) 𝓔} (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl j) :
    j.SemIn (Specified.Ref.raSafety (overT 𝔸) Designated.SC.Std.specs_valid) E :=
  Vff77e904.RAV.sound_ra_std_byThread E h𝓔 hLaw hLe hDet hU hUN hRo h.toPrevious

end RAV

end SSA.V2cf150ea
