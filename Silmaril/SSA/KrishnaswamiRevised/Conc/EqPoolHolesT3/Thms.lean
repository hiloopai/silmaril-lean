module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHolesT3.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} [Nonempty T.Fml]

variable {Sg : Specs I} {𝓔 : CEffAlgRev T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensRev Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

variable {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}

/-- **(T3), for a set of rules.**  Let the laws at the flag `b` hold of the equality of pools, and, if
`R` has a rule `eq-effect`, let pools keep the predicates of effects; if it has the rule `det`, or
`fix-unif`, let pools have what the rule asks.  Then an equation of regions
with the flag `b` that is derived with the rules of `R` is an equality by programs with holes. -/
theorem CDerOnRev.ctxEq (hLaw : (EqSemRev.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b) {R : CRuleRev → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (EqSemRev.pool T hE hI hW1 hL).KeepsEff Es)
    (hDet : R .det → (EqSemRev.pool T hE hI hW1 hL).DetSound Es)
    (hU : R .fixUnif → (EqSemRev.pool T hE hI hW1 hL).Unif)
    (h : CDerOnRev Sg 𝓔 Ax R (.eqReg b L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqRegRev.ctxEq hE hI hW1 hL
    (CDerOnRev.eq_sound_of hE hI hW1 hW2 hL hSg hG _ hLaw hK hDet hU (j := .reg L r r' P) h)

/-- **(T3).**  Let the laws hold of the equality of pools, and let pools keep the predicates of
effects and have what `det` and `fix-unif` ask.  Then a derivable equation of regions is an equality by programs with holes: `r ≅ r' : P`. -/
theorem CEqRev.ctxEq (hLaw : ∀ b, (EqSemRev.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b)
    (hK : (EqSemRev.pool T hE hI hW1 hL).KeepsEff Es)
    (hDet : (EqSemRev.pool T hE hI hW1 hL).DetSound Es) (hU : (EqSemRev.pool T hE hI hW1 hL).Unif)
    (h : CEqRev Sg 𝓔 Ax b (.reg L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqRegRev.ctxEq hE hI hW1 hL
    (CEqRev.sound hE hI hW1 hW2 hL hSg hG (fun _ => EqSemRev.pool T hE hI hW1 hL) hLaw hK
      (fun _ => hDet) (fun _ => hU) h)

end Ref

end SSA
