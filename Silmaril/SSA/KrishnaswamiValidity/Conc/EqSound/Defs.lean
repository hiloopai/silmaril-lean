module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSound.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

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

/-- **(T2)**: a derived equation with the flag `b` holds of `E b`, if each `E b` satisfies the laws at
`b` and `E false` keeps the predicates of effects: both sides are valid, and at each part of the
precondition, for every environment, their denotations are related. -/
theorem Graded.CEq.sound (E : Bool → EqSemD16 T) (hLaw : ∀ b, (E b).SatGraded Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound9BA Es) (hU : ∀ b, (E b).Unif)
    {j : CEqJ9BA T} (h : Graded.CEq Sg 𝓔 Ax b j) : j.Holds (E b) := by
  cases j <;> exact Graded.CDer.sound hE hI hW1 hL hSg hG E hLaw hK hDet hU h

/-- An equation derived without a law of threads holds of every `E` that satisfies the laws
that are not laws of threads and keeps the predicates of effects: of the inner equality `≈` of
(D12). -/
theorem Graded.CEq.sound_inner (E : EqSemD16 T) (hLaw : E.SatGraded Es 𝓔 Ax false) (hK : E.KeepsEff Es)
    (hDet : E.DetSound9BA Es) (hU : E.Unif) {j : CEqJ9BA T} (h : Graded.CEq Sg 𝓔 Ax false j) :
    j.Holds E := by
  cases j <;> exact Graded.CDer.sound_inner hE hI hW1 hL hSg hG E hLaw hK hDet hU h

end Ref

end SSA
