module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqTEqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHolesT3.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} [Nonempty T.Fml]

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg hAx

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

/-- **(T3), with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes. -/
theorem CDerOn.ctxEq_inner (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL
    (CDerOn.eq_sound_pool_inner hE hI hW1 hL hSg h𝓔 hAx (j := .reg L r r' P) h)

/-- **(T3), with the laws of threads.**  Let the equality of pools satisfy the laws, where `R true`
has the rule `law`, and have what the rules `det` and `fix-unif` ask, where `R true` has them.  Then an
equation of regions at the flag `true` that is derived with the rules of `R` is an equality by
programs with holes. -/
theorem CDerOn.ctxEq_thr (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.pool T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.pool T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL
    (CDerOn.eq_sound_pool_thr hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU (j := .reg L r r' P) h)

/-- **(T3), for an equation derivable with no law of threads**: it is an equality by programs
with holes, `r ≅ r' : P`. -/
theorem CEq.ctxEq_inner (h𝓔 : 𝓔.ActValid) (h : CEq Sg.lift 𝓔 Ax false (.reg L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_inner hE hI hW1 hL hSg hAx h𝓔 (CDer.toOn h)

/-- **(T3), for a derivable equation.**  Let the equality of pools satisfy the laws and have what
`det` and `fix-unif` ask.  Then a derivable equation of regions is an equality by programs with
holes. -/
theorem CEq.ctxEq_thr (h𝓔 : 𝓔.ActValid)
    (hLaw : (EqSem.pool T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : (EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : (EqSem.pool T hE hI hW1 hL).Unif) (h : CEq Sg.lift 𝓔 Ax true (.reg L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_thr hE hI hW1 hL hSg hAx h𝓔 (fun _ => hLaw) (fun _ => hDet) (fun _ => hU)
    (CDer.toOn h)

end Ref

end SSA.RunOrder
