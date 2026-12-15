module

public import Silmaril.SSA.Krishnaswami.Conc.EqSound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

theorem CDerOn.proof_eq_sound_of (E : EqSem T) (hLaw : E.Sat Es 𝓔 Ax b) {R : CRule → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → E.KeepsEff Es) {j : CEqJ T}
    (h : CDerOn Sg 𝓔 Ax R (j.judg b)) : j.Holds E := by
  cases b with
  | false =>
    have := CDerOn.sound (E.pick (EqSem.ofSafe T hE hW1)) hE hI hW1 hW2 hL hSg hG
      (fun _ b => by
        cases b with
        | false => exact hLaw
        | true => exact EqSem.ofSafe_sat hE hW1 Es true) hK h
    cases j <;> exact this
  | true =>
    have := CDerOn.sound (fun _ => E) hE hI hW1 hW2 hL hSg hG
      (fun _ b => by
        cases b with
        | false => exact hLaw.mono
        | true => exact hLaw) hK h
    cases j <;> exact this

end Ref

end SSA
