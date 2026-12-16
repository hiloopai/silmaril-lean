module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqSound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqPool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqUnif.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolUnifEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqSound.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hE hI hW1 hL hSg hAx

theorem CDerOn9BA.proof_sem_pool {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {j : CJudg9BA T 𝓔}
    (h : CDerOn9BA Sg 𝓔 Ax R j) :
    j.Sem ((EqSemD16.ofTEq T hE hI hW1).pick (EqSemD16.pool T hE hI hW1 hL))
      (EffSemD16.std hE hI hW1 hL) :=
  CDerOn9BA.sound ((EqSemD16.ofTEq T hE hI hW1).pick (EqSemD16.pool T hE hI hW1 hL)) hE hI hW1 hL hSg
    (EffGens9BA.std hE hI hW1 hL hSg 𝓔)
    (fun b hc => by
      cases b with
      | false => exact sat_ofTEq_inner9BA hE hI hW1 hL hAx
      | true => exact hLaw hc)
    (fun _ => keepsEff_ofTEqD16 hE hI hW1 hL)
    (fun b hc => by
      cases b with
      | false => exact EqSemD16.ofTEq_detSound9BA hE hI hW1 hL
      | true => exact hDet hc)
    (fun b hc => by
      cases b with
      | false => exact EqSemD16.ofTEq_unif hE hI hW1
      | true => exact hU hc)
    (fun b _ => by
      cases b with
      | false => exact EqSemD16.Unif.unifN (EqSemD16.ofTEq_unif hE hI hW1)
      | true => exact EqSemD16.pool_unifN T hE hI hW1 hL) h

theorem CDerOn9BA.proof_eq_sound_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ9BA T}
    (h : CDerOn9BA Sg 𝓔 Ax R (j.judg false)) : j.Holds (EqSemD16.ofTEq T hE hI hW1) :=
  CDerOn9BA.eq_sound_of hE hI hW1 hL hSg (EffGens9BA.std hE hI hW1 hL hSg 𝓔)
    (EqSemD16.ofTEq T hE hI hW1) (sat_ofTEq_inner9BA hE hI hW1 hL hAx)
    (fun _ => keepsEff_ofTEqD16 hE hI hW1 hL) (fun _ => EqSemD16.ofTEq_detSound9BA hE hI hW1 hL)
    (fun _ => EqSemD16.ofTEq_unif hE hI hW1)
    (fun _ => EqSemD16.Unif.unifN (EqSemD16.ofTEq_unif hE hI hW1)) h

theorem CDerOn9BA.proof_safe_any {R : Bool → CRuleD16 → Prop} {j : CJudg9BA T 𝓔}
    (h : CDerOn9BA Sg 𝓔 Ax R j) : j.Safe :=
  (CDerOn9BA.valid_of hE hI hW1 hL hSg (EffGens9BA.std hE hI hW1 hL hSg 𝓔)
    (EqSemD16.ofTEq T hE hI hW1) (fun _ => sat_ofTEq_inner9BA hE hI hW1 hL hAx)
    (fun _ => keepsEff_ofTEqD16 hE hI hW1 hL) (fun _ => EqSemD16.ofTEq_detSound9BA hE hI hW1 hL)
    (fun _ => EqSemD16.ofTEq_unif hE hI hW1)
    (fun _ => EqSemD16.Unif.unifN (EqSemD16.ofTEq_unif hE hI hW1)) h).1

end Ref

end SSA
