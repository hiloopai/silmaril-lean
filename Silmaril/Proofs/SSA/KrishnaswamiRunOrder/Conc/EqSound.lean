module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSound.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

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

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

theorem CDerOn.proof_eq_sound_of (E : EqSem T) (hLaw : E.SatRun Es 𝓔 Ax b) {R : Bool → CRuleD16 → Prop}
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E.KeepsEff Es)
    (hDet : R false .det ∨ R b .det → E.DetSound Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (j.judg b)) : j.Holds E := by
  cases b with
  | false =>
    have := CDerOn.sound (E.pick (EqSem.ofSafe T hE hW1)) hE hI hW1 hL hSg hG
      (fun b _ => by
        cases b with
        | false => exact hLaw
        | true => exact RunOrder.SC.EqSem.ofSafe_sat hE hW1 Es true) hK
      (fun b hc => by
        cases b with
        | false => exact hDet (.inl hc)
        | true => exact EqSem.ofSafe_detSound hE hW1 Es)
      (fun b hc => by
        cases b with
        | false => exact hU (.inl hc)
        | true => exact EqSem.ofSafe_unif hE hW1)
      (fun b hc => by
        cases b with
        | false => exact hUN (.inl hc)
        | true => exact EqSem.Unif.unifN (EqSem.ofSafe_unif hE hW1)) h
    cases j <;> exact this
  | true =>
    have := CDerOn.sound (fun _ => E) hE hI hW1 hL hSg hG
      (fun b _ => by
        cases b with
        | false => exact hLaw.mono
        | true => exact hLaw) hK
      (fun b hc => hDet (by cases b with | false => exact .inl hc | true => exact .inr hc))
      (fun b hc => hU (by cases b with | false => exact .inl hc | true => exact .inr hc))
      (fun b hc => hUN (by cases b with | false => exact .inl hc | true => exact .inr hc)) h
    cases j <;> exact this

end Ref

end SSA.RunOrder
