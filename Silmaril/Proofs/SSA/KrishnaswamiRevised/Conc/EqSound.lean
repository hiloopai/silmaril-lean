module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSound.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {Sg : Specs I} {𝓔 : CEffAlgRev T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensRev Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

theorem CDerOnRev.proof_eq_sound_of (E : EqSemRev T) (hLaw : E.Sat Es 𝓔 Ax b) {R : CRuleRev → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → E.KeepsEff Es)
    (hDet : R .det → E.DetSound Es) (hU : R .fixUnif → E.Unif) {j : CEqJ T}
    (h : CDerOnRev Sg 𝓔 Ax R (j.judgRev b)) : j.HoldsRev E := by
  cases b with
  | false =>
    have := CDerOnRev.sound (E.pick (EqSemRev.ofSafe T hE hW1)) hE hI hW1 hW2 hL hSg hG
      (fun _ b => by
        cases b with
        | false => exact hLaw
        | true => exact EqSemRev.ofSafe_sat hE hW1 Es true) hK
      (fun hc b => by
        cases b with
        | false => exact hDet hc
        | true => exact EqSemRev.ofSafe_detSound hE hW1 Es)
      (fun hc b => by
        cases b with
        | false => exact hU hc
        | true => exact EqSemRev.ofSafe_unif hE hW1) h
    cases j <;> exact this
  | true =>
    have := CDerOnRev.sound (fun _ => E) hE hI hW1 hW2 hL hSg hG
      (fun _ b => by
        cases b with
        | false => exact hLaw.mono
        | true => exact hLaw) hK (fun hc _ => hDet hc) (fun hc _ => hU hc) h
    cases j <;> exact this

end Ref

end SSA
