module

public import Silmaril.SSA.KrishnaswamiStep2.RA.SafetyInstRuns.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInstRuns.lean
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

/-- Soundness in the RA safety relation with equality on runs and segment effects. -/
theorem CDerOn.sound_ra_runsSeg (E : Bool → EqSemRuns T) {Es : EffSem I}
    {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemInRunsSeg (Specified.Ref.raSafety R hSg) E Es :=
  Vff77e904.Ref.CDerOn.sound_ra_runsSeg R E hSg hG hA1 hLaw hK hDet hU hUN h.toPrevious

/-- Extract RA safety for a typing from soundness with segment effects. -/
theorem CDerOn.rsafe_ty_runsSeg (E : Bool → EqSemRuns T) {Es : EffSem I}
    {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : CDerOn Sg.lift 𝓔 Ax Rl j) : Vff77e904.Ref.CJudg.RSafe R j :=
  Vff77e904.Ref.CDerOn.rsafe_ty_runsSeg R E hSg hG hA1 hLaw hK hDet hU hUN hj h.toPrevious

end Ref

namespace RAV

open Designated.SC.Std (thr specs model)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Specialize equality on runs and segment effects to the standard heap. -/
theorem sound_ra_std_runsSeg {𝓔 : CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)}
    (E : Bool → EqSemRuns (thr 𝔸)) {Es : EffSem (model 𝔸)} {Rl : Bool → CRuleD16 → Prop}
    (hG : Vff77e904.SC.EffGens Es (specs 𝔸) 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg (thr 𝔸) 𝓔} (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl j) :
    j.SemInRunsSeg (Specified.Ref.raSafety (overT 𝔸) Designated.SC.Std.specs_valid) E Es :=
  Vff77e904.RAV.sound_ra_std_runsSeg E hG hA1 hLaw hK hDet hU hUN h.toPrevious

end RAV

end SSA.V2cf150ea
