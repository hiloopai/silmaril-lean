module

public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiSoundIn.RA.SafetyInstOrder.Thms

/-!
# Threadwise RA soundness with effect subsumption

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/SafetyInstOrder.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_sound_ra_byThread (E : Bool → EqSemRuns T) {Rl : Bool → CRule → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRo : CRule.NoRo Rl)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (Specified.Ref.raSafety R hSg) E := by
  have bridge := Vff77e904.Ref.raSafety_toRuns (T := T) (𝓔 := 𝓔) R hSg
  exact CDerOn.soundIn (Specified.Ref.raSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hnb
    (fun b hb => V8360033b.Ref.Safety.Moded.ToRuns.satOrderIn bridge (hLaw b hb)) hLe
    (fun b hb => V8360033b.Ref.Safety.Moded.ToRuns.detSoundOrderIn bridge (hDet b hb)) hU hUN
    (fun hb => (hRo.1 hb).elim) (fun hb => (hRo.2 hb).elim)
    (V8360033b.Ref.Safety.Moded.ToRuns.toRunsPart bridge) h

theorem CDerOn.proof_rsafe_ty_byThread (E : Bool → EqSemRuns T) {Rl : Bool → CRule → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRo : CRule.NoRo Rl)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : CDerOn Sg.lift 𝓔 Ax Rl j) : Vff77e904.Ref.CJudg.RSafe R j := by
  have hin := CDerOn.proof_sound_ra_byThread R E hSg h𝓔 hnb hLaw hLe hDet hU hUN hRo h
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

end SSA.V029ee33c
