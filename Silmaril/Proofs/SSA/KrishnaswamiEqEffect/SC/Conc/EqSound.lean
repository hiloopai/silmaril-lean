module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqSound.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EqSound.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

theorem CDerOn.proof_eq_sound_of (E : EqSem T) (hLaw : Vff77e904.SC.EqSem.Sat E Es 𝓔 Ax b) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E.KeepsEff Es)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R false .det ∨ R b .det → E.DetSound Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Ref.CEqJ.judg b j)) : j.Holds E := by
  cases b with
  | false =>
    have := CDerOn.sound_seg (E.pick (EqSem.ofSafe T hE hW1)) hE hI hW1 hL hSg hG hA1
      (fun b _ => by
        cases b with
        | false => exact hLaw
        | true => exact Vff77e904.SC.EqSem.ofSafe_sat hE hW1 Es true) hK hEE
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
    have := CDerOn.sound_seg (fun _ => E) hE hI hW1 hL hSg hG hA1
      (fun b _ => by
        cases b with
        | false => exact hLaw.mono
        | true => exact hLaw) hK hEE
      (fun b hc => hDet (by cases b with | false => exact .inl hc | true => exact .inr hc))
      (fun b hc => hU (by cases b with | false => exact .inl hc | true => exact .inr hc))
      (fun b hc => hUN (by cases b with | false => exact .inl hc | true => exact .inr hc)) h
    cases j <;> exact this

end Ref

end SSA.Va743ddf4
