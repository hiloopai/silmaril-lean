module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolHolesT3.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EqPoolHolesT3.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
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

theorem CDerOn.ctxEq_inner (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL
    (CDerOn.eq_sound_poolS_inner hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 (j := .reg L r r' P) h)

theorem CDerOn.ctxEq_thrS (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL
    (CDerOn.eq_sound_poolS_thr hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU (j := .reg L r r' P) h)

theorem CEq.ctxEq_inner (h𝓔 : 𝓔.ActValid) (hA1 : 𝓔.NoAcquire1)
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (.eqReg false L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_inner hE hI hW1 hL hSg hAx h𝓔 (fun _ _ => hA1) CRule.EqEffFalse.noTrue h

theorem CEq.ctxEq_thrS (h𝓔 : 𝓔.ActValid) (hA1 : 𝓔.NoAcquire1)
    (hLaw : Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (.eqReg true L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_thrS hE hI hW1 hL hSg hAx h𝓔 (fun _ _ => hA1) CRule.EqEffFalse.noTrue (fun _ => hLaw) (fun _ => hDet)
    (fun _ => hU) h

end Ref

end SSA.Va743ddf4
