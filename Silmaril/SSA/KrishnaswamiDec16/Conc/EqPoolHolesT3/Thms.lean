module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHolesT3.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} [Nonempty T.Fml]

variable {Sg : SpecsD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → TEqAtD16 L s s' P)

include hE hI hW1 hL hSg hAx

variable {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}

/-- **(T3), with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes. -/
theorem CDerOnD16.ctxEq_inner {R : Bool → CRuleD16 → Prop}
    (h : CDerOnD16 Sg 𝓔 Ax R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  CEqRegD16.ctxEq hE hI hW1 hL
    (CDerOnD16.eq_sound_pool_inner hE hI hW1 hL hSg hAx (j := .reg L r r' P) h)

/-- **(T3), with the laws of threads.**  Let the equality of pools satisfy the laws, where `R true`
has the rule `law`, and have what the rules `det` and `fix-unif` ask, where `R true` has them.  Then an
equation of regions at the flag `true` that is derived with the rules of `R` is an equality by
programs with holes. -/
theorem CDerOnD16.ctxEq_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif)
    (h : CDerOnD16 Sg 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  CEqRegD16.ctxEq hE hI hW1 hL
    (CDerOnD16.eq_sound_pool_thr hE hI hW1 hL hSg hAx hLaw hDet hU (j := .reg L r r' P) h)

/-- **(T3), for an equation derivable with no law of threads**: it is an equality by programs
with holes, `r ≅ r' : P`. -/
theorem CEqD16.ctxEq_inner (h : CEqD16 Sg 𝓔 Ax false (.reg L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  CDerOnD16.ctxEq_inner hE hI hW1 hL hSg hAx (CDerD16.toOn h)

/-- **(T3), for a derivable equation.**  Let the equality of pools satisfy the laws and have what
`det` and `fix-unif` ask.  Then a derivable equation of regions is an equality by programs with
holes. -/
theorem CEqD16.ctxEq_thr
    (hLaw : (EqSemD16.pool T hE hI hW1 hL).Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : (EqSemD16.pool T hE hI hW1 hL).DetSound (EffSemD16.std hE hI hW1 hL))
    (hU : (EqSemD16.pool T hE hI hW1 hL).Unif) (h : CEqD16 Sg 𝓔 Ax true (.reg L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  CDerOnD16.ctxEq_thr hE hI hW1 hL hSg hAx (fun _ => hLaw) (fun _ => hDet) (fun _ => hU)
    (CDerD16.toOn h)

end Ref

end SSA
