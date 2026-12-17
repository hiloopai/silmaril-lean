module

public import Silmaril.SSA.KrishnaswamiRunOrder.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundEqRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInstRuns.lean
   Revision bef04c9a2dff898a97acce06c42bdf1cdf917c57.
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

theorem _root_.SSA.Specified.Ref.proof_sr_raSafety_toRuns (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    (Specified.Ref.raSafety R hSg).ToRuns 𝓔 :=
  (Specified.Ref.raSafety_toSC R hSg).toRuns

theorem CDerOn.proof_sr_sound_ra_runs (E : Bool → EqSemRuns T) {Es : EffSem I}
    {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemInRuns (Specified.Ref.raSafety R hSg) E Es :=
  CDerOn.soundInRuns (Specified.Ref.raSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hG hLaw hK hDet hU hUN
    (fun _ _ μ => by
      cases μ with
      | part => exact SafeRel.RoInv.toAt raPart_roInv _
      | tot => exact SafeRel.RoInv.toAt raTot_roInv _)
    (Specified.Ref.proof_sr_raSafety_toRuns R hSg) h

theorem CDerOn.proof_sr_rsafe_ty_runs (E : Bool → EqSemRuns T) {Es : EffSem I}
    {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : CDerOn Sg.lift 𝓔 Ax Rl j) : CJudg.RSafe R j := by
  have hin := CDerOn.proof_sr_sound_ra_runs R E hSg hG hLaw hK hDet hU hUN h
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
