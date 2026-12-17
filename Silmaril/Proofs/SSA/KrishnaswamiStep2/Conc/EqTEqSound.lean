module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqPool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolUnifEq.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqSound.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hAx

theorem CDerOn.proof_sem_poolS {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemSeg ((EqSem.ofTEq T hE hI hW1).pick (Designated.SC.EqSem.pool T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  CDerOn.sound_seg ((EqSem.ofTEq T hE hI hW1).pick (Designated.SC.EqSem.pool T hE hI hW1 hL)) hE hI hW1 hL hSg
    (SC.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔) hA1
    (fun b hc => by
      cases b with
      | false => exact sat_ofTEq_inner hE hI hW1 hL hAx
      | true => exact hLaw hc)
    (fun _ => keepsEff_ofTEq hE hI hW1 hL)
    (fun b hc => by
      cases b with
      | false => exact EqSem.ofTEq_detSound hE hI hW1 hL
      | true => exact hDet hc)
    (fun b hc => by
      cases b with
      | false => exact EqSem.ofTEq_unif hE hI hW1
      | true => exact hU hc)
    (fun b _ => by
      cases b with
      | false => exact EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW1)
      | true => exact Designated.SC.EqSem.pool_unifN T hE hI hW1 hL) h

theorem CDerOn.proof_eq_sound_teq {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Ref.CEqJ.judg false j)) : j.Holds (EqSem.ofTEq T hE hI hW1) :=
  CDerOn.eq_sound_of hE hI hW1 hL hSg (SC.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
    (EqSem.ofTEq T hE hI hW1) (sat_ofTEq_inner hE hI hW1 hL hAx) hA1
    (fun _ => keepsEff_ofTEq hE hI hW1 hL) (fun _ => EqSem.ofTEq_detSound hE hI hW1 hL)
    (fun _ => EqSem.ofTEq_unif hE hI hW1)
    (fun _ => EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW1)) h

theorem CDerOn.proof_safe_any {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SafeByThread :=
  (CDerOn.valid_of_seg hE hI hW1 hL hSg (SC.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
    (EqSem.ofTEq T hE hI hW1) hA1 (fun _ => sat_ofTEq_inner hE hI hW1 hL hAx)
    (fun _ => keepsEff_ofTEq hE hI hW1 hL) (fun _ => EqSem.ofTEq_detSound hE hI hW1 hL)
    (fun _ => EqSem.ofTEq_unif hE hI hW1)
    (fun _ => EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW1)) h).1

end Ref

end SSA.Vff77e904
