module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSound.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The equation holds of `E`. -/
def CEqJ.Holds (E : EqSem T) : CEqJ T → Prop
  | .reg L r r' P => CEqReg E L r r' P
  | .lab L t t' M => CEqLab E L t t' M

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

/-- **(T2)**: a derived equation with the flag `b` holds of `E b`, if each `E b` satisfies the laws at
`b` and `E false` keeps the predicates of effects: both sides are valid, and at each part of the
precondition, for every environment, their denotations are related. -/
theorem CEq.sound (E : Bool → EqSem T) (hLaw : ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CEqJ T} (h : CEq Sg 𝓔 Ax b j) : j.Holds (E b) := by
  cases j <;> exact CDer.sound hE hI hW1 hL hSg hG E hLaw hK hDet hU h

/-- An equation derived without a law of threads holds of every `E` that satisfies the laws
that are not laws of threads and keeps the predicates of effects: of the inner equality `≈` of
(D12). -/
theorem CEq.sound_inner (E : EqSem T) (hLaw : E.Sat Es 𝓔 Ax false) (hK : E.KeepsEff Es)
    (hDet : E.DetSound Es) (hU : E.Unif) {j : CEqJ T} (h : CEq Sg 𝓔 Ax false j) :
    j.Holds E := by
  cases j <;> exact CDer.sound_inner hE hI hW1 hL hSg hG E hLaw hK hDet hU h

end Ref

end SSA.Designated
