module

public import Silmaril.SSA.Krishnaswami.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSound.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The equation holds of `E`. -/
def CEqJ.HoldsRev (E : EqSemRev T) : CEqJ T → Prop
  | .reg L r r' P => CEqRegRev E L r r' P
  | .lab L t t' M => CEqLabRev E L t t' M

variable {Sg : Specs I} {𝓔 : CEffAlgRev T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensRev Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

/-- **(T2)**: a derived equation with the flag `b` holds of `E b`, if each `E b` satisfies the laws at
`b` and `E false` keeps the predicates of effects: both sides are valid, and at each part of the
precondition, for every environment, their denotations are related. -/
theorem CEqRev.sound (E : Bool → EqSemRev T) (hLaw : ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CEqJ T} (h : CEqRev Sg 𝓔 Ax b j) : j.HoldsRev (E b) := by
  cases j <;> exact CDerRev.sound hE hI hW1 hW2 hL hSg hG E hLaw hK hDet hU h

/-- An equation derived without a law of threads holds of every `E` that satisfies the laws
that are not laws of threads and keeps the predicates of effects: of the inner equality `≈` of
(D12). -/
theorem CEqRev.sound_inner (E : EqSemRev T) (hLaw : E.Sat Es 𝓔 Ax false) (hK : E.KeepsEff Es)
    (hDet : E.DetSound Es) (hU : E.Unif) {j : CEqJ T} (h : CEqRev Sg 𝓔 Ax false j) :
    j.HoldsRev E := by
  cases j <;> exact CDerRev.sound_inner hE hI hW1 hW2 hL hSg hG E hLaw hK hDet hU h

end Ref

end SSA
