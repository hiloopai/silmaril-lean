module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHolesT3.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} [Nonempty T.Fml]

variable {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hE hI hW1 hL hSg hAx

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg}
  {P : CAssnD16 T Γ}

/-- **(T3), with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes. -/
theorem CDerOn9BA.ctxEq_inner {R : Bool → CRuleD16 → Prop}
    (h : CDerOn9BA Sg 𝓔 Ax R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  CEqReg9BA.ctxEq hE hI hW1 hL
    (CDerOn9BA.eq_sound_pool_inner hE hI hW1 hL hSg hAx (j := .reg L r r' P) h)

/-- **(T3), with the laws of threads.**  Let the equality of pools satisfy the laws, where `R true`
has the rule `law`, and have what the rules `det` and `fix-unif` ask, where `R true` has them.  Then an
equation of regions at the flag `true` that is derived with the rules of `R` is an equality by
programs with holes. -/
theorem CDerOn9BA.ctxEq_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif)
    (h : CDerOn9BA Sg 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  CEqReg9BA.ctxEq hE hI hW1 hL
    (CDerOn9BA.eq_sound_pool_thr hE hI hW1 hL hSg hAx hLaw hDet hU (j := .reg L r r' P) h)

/-- **(T3), for an equation derivable with no law of threads**: it is an equality by programs
with holes, `r ≅ r' : P`. -/
theorem CEq9BA.ctxEq_inner (h : CEq9BA Sg 𝓔 Ax false (.reg L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  CDerOn9BA.ctxEq_inner hE hI hW1 hL hSg hAx (CDer9BA.toOn h)

/-- **(T3), for a derivable equation.**  Let the equality of pools satisfy the laws and have what
`det` and `fix-unif` ask.  Then a derivable equation of regions is an equality by programs with
holes. -/
theorem CEq9BA.ctxEq_thr
    (hLaw : (EqSemD16.pool T hE hI hW1 hL).Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : (EqSemD16.pool T hE hI hW1 hL).Unif) (h : CEq9BA Sg 𝓔 Ax true (.reg L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  CDerOn9BA.ctxEq_thr hE hI hW1 hL hSg hAx (fun _ => hLaw) (fun _ => hDet) (fun _ => hU)
    (CDer9BA.toOn h)

end Ref

end SSA
