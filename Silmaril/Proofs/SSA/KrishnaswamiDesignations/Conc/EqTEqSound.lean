module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqPool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolUnifEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqSound.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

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

theorem CDerOn.proof_sem_pool {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.pool T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) :
    j.Sem ((EqSem.ofTEq T hE hI hW1).pick (EqSem.pool T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  CDerOn.sound ((EqSem.ofTEq T hE hI hW1).pick (EqSem.pool T hE hI hW1 hL)) hE hI hW1 hL hSg
    (EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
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
      | true => exact EqSem.pool_unifN T hE hI hW1 hL) h

theorem CDerOn.proof_eq_sound_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ T}
    (h : CDerOn Sg 𝓔 Ax R (j.judg false)) : j.Holds (EqSem.ofTEq T hE hI hW1) :=
  CDerOn.eq_sound_of hE hI hW1 hL hSg (EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
    (EqSem.ofTEq T hE hI hW1) (sat_ofTEq_inner hE hI hW1 hL hAx)
    (fun _ => keepsEff_ofTEq hE hI hW1 hL) (fun _ => EqSem.ofTEq_detSound hE hI hW1 hL)
    (fun _ => EqSem.ofTEq_unif hE hI hW1)
    (fun _ => EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW1)) h

theorem CDerOn.proof_safe_any {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.Safe :=
  (CDerOn.valid_of hE hI hW1 hL hSg (EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
    (EqSem.ofTEq T hE hI hW1) (fun _ => sat_ofTEq_inner hE hI hW1 hL hAx)
    (fun _ => keepsEff_ofTEq hE hI hW1 hL) (fun _ => EqSem.ofTEq_detSound hE hI hW1 hL)
    (fun _ => EqSem.ofTEq_unif hE hI hW1)
    (fun _ => EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW1)) h).1

end Ref

end SSA.Designated
