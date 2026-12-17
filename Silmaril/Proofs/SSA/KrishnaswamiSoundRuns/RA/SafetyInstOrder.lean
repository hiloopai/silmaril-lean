module

public import Silmaril.SSA.KrishnaswamiSoundRuns.RA.SafetyInstRuns.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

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

theorem CDerOn.proof_sr_sound_ra_order (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hDS : DetSeq T) (hDF : DetLoop T)
    (hLaw : ∀ b, Rl b .law → (E b).SatOrder 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → (E b).DetSoundOrder) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, ¬ Rl b .roInv)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemInOrder (Specified.Ref.raSafety R hSg) E :=
  CDerOn.soundInOrder (Specified.Ref.raSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hnb hDS hDF hLaw hLe hDet
    hU hUN (fun b hb => (hRo b hb).elim) (Specified.Ref.raSafety_toRuns R hSg) h

theorem CDerOn.proof_sr_rsafe_ty_order (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hDS : DetSeq T) (hDF : DetLoop T)
    (hLaw : ∀ b, Rl b .law → (E b).SatOrder 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → (E b).DetSoundOrder) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, ¬ Rl b .roInv)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : CDerOn Sg.lift 𝓔 Ax Rl j) : CJudg.RSafe R j := by
  have hin := CDerOn.proof_sr_sound_ra_order R E hSg h𝓔 hnb hDS hDF hLaw hLe hDet hU hUN hRo h
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact raPart_validReg.1 hin.1
    | tot => exact (rValidRegT_iff R).2 ((raTot_validReg_sc R).1 hin.1)
  | lab μ L t M =>
    cases μ with
    | part => exact raPart_validLab.1 hin.1
    | tot => exact (rValidLabT_iff R).2 ((raTot_validLab_sc R).1 hin.1)
  | eqReg b L r r' P => exact hj.elim
  | eqLab b L t t' M => exact hj.elim

end Ref

end SSA.RunOrder
