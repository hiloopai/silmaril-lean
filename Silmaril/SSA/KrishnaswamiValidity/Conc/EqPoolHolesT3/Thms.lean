module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHolesT3.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} [Nonempty T.Fml]

variable {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}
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
theorem Graded.CDerOn.ctxEq_inner (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  CEqReg9BA.ctxEq hE hI hW1 hL
    (Graded.CDerOn.eq_sound_pool_inner hE hI hW1 hL hSg h𝓔 hAx (j := .reg L r r' P) h)

/-- **(T3), with the laws of threads.**  Let the equality of pools satisfy the laws, where `R true`
has the rule `law`, and have what the rules `det` and `fix-unif` ask, where `R true` has them.  Then an
equation of regions at the flag `true` that is derived with the rules of `R` is an equality by
programs with holes. -/
theorem Graded.CDerOn.ctxEq_thr (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif)
    (h : Graded.CDerOn Sg 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  CEqReg9BA.ctxEq hE hI hW1 hL
    (Graded.CDerOn.eq_sound_pool_thr hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU (j := .reg L r r' P) h)

/-- **(T3), for an equation derivable with no law of threads**: it is an equality by programs
with holes, `r ≅ r' : P`. -/
theorem Graded.CEq.ctxEq_inner (h𝓔 : 𝓔.ActValid) (h : Graded.CEq Sg 𝓔 Ax false (.reg L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  Graded.CDerOn.ctxEq_inner hE hI hW1 hL hSg hAx h𝓔 (Graded.CDer.toOn h)

/-- **(T3), for a derivable equation.**  Let the equality of pools satisfy the laws and have what
`det` and `fix-unif` ask.  Then a derivable equation of regions is an equality by programs with
holes. -/
theorem Graded.CEq.ctxEq_thr (h𝓔 : 𝓔.ActValid)
    (hLaw : (EqSemD16.pool T hE hI hW1 hL).SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : (EqSemD16.pool T hE hI hW1 hL).Unif) (h : Graded.CEq Sg 𝓔 Ax true (.reg L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  Graded.CDerOn.ctxEq_thr hE hI hW1 hL hSg hAx h𝓔 (fun _ => hLaw) (fun _ => hDet) (fun _ => hU)
    (Graded.CDer.toOn h)

end Ref

end SSA
