module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqSound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSound.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T} {Es : EffSemD16 I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Graded.EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

theorem Graded.CDerOn.proof_eq_sound_of (E : EqSemD16 T) (hLaw : E.SatGraded Es 𝓔 Ax b) {R : Bool → CRuleD16 → Prop}
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E.KeepsEff Es)
    (hDet : R false .det ∨ R b .det → E.DetSound9BA Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ9BA T}
    (h : Graded.CDerOn Sg 𝓔 Ax R (j.judgGraded b)) : j.Holds E := by
  cases b with
  | false =>
    have := Graded.CDerOn.sound (E.pick (EqSemD16.ofSafe T hE hW1)) hE hI hW1 hL hSg hG
      (fun b _ => by
        cases b with
        | false => exact hLaw
        | true => exact EqSemD16.ofSafe_satGraded hE hW1 Es true) hK
      (fun b hc => by
        cases b with
        | false => exact hDet (.inl hc)
        | true => exact EqSemD16.ofSafe_detSound9BA hE hW1 Es)
      (fun b hc => by
        cases b with
        | false => exact hU (.inl hc)
        | true => exact EqSemD16.ofSafe_unif hE hW1)
      (fun b hc => by
        cases b with
        | false => exact hUN (.inl hc)
        | true => exact EqSemD16.Unif.unifN (EqSemD16.ofSafe_unif hE hW1)) h
    cases j <;> exact this
  | true =>
    have := Graded.CDerOn.sound (fun _ => E) hE hI hW1 hL hSg hG
      (fun b _ => by
        cases b with
        | false => exact hLaw.mono
        | true => exact hLaw) hK
      (fun b hc => hDet (by cases b with | false => exact .inl hc | true => exact .inr hc))
      (fun b hc => hU (by cases b with | false => exact .inl hc | true => exact .inr hc))
      (fun b hc => hUN (by cases b with | false => exact .inl hc | true => exact .inr hc)) h
    cases j <;> exact this

end Ref

end SSA
