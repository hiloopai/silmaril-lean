module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHolesT3.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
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
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL
    (CDerOn.eq_sound_poolS_inner hE hI hW1 hL hSg h𝓔 hAx hA1 (j := .reg L r r' P) h)

theorem CDerOn.ctxEq_thrS (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL
    (CDerOn.eq_sound_poolS_thr hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU (j := .reg L r r' P) h)

/-- **(T3), for an equation derivable with no law of threads**: it is an equality by programs
with holes, `r ≅ r' : P`. -/
theorem CEq.ctxEq_inner (h𝓔 : 𝓔.ActValid) (hA1 : 𝓔.NoAcquire1)
    (h : CEq Sg.lift 𝓔 Ax false (.reg L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_inner hE hI hW1 hL hSg hAx h𝓔 (fun _ _ => hA1) (CDer.toOn h)

/-- **(T3), for a derivable equation.**  Let the equality of pools satisfy the laws and have what
`det` and `fix-unif` ask.  Then a derivable equation of regions is an equality by programs with
holes. -/
theorem CEq.ctxEq_thrS (h𝓔 : 𝓔.ActValid) (hA1 : 𝓔.NoAcquire1)
    (hLaw : SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif) (h : CEq Sg.lift 𝓔 Ax true (.reg L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_thrS hE hI hW1 hL hSg hAx h𝓔 (fun _ _ => hA1) (fun _ => hLaw) (fun _ => hDet)
    (fun _ => hU) (CDer.toOn h)

end Ref

end SSA.Vff77e904
