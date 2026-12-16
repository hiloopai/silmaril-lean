module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqPool.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnifEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqSound.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
  {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → TEqAtD16 L s s' P)

include hE hI hW1 hL hSg hAx

theorem CDerOnD16.proof_sem_pool {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) :
    j.Sem ((EqSemD16.ofTEq T hE hI hW1).pick (EqSemD16.pool T hE hI hW1 hL))
      (EffSemD16.std hE hI hW1 hL) :=
  CDerOnD16.sound ((EqSemD16.ofTEq T hE hI hW1).pick (EqSemD16.pool T hE hI hW1 hL)) hE hI hW1 hL hSg
    (EffGensD16.std hE hI hW1 hL hSg 𝓔)
    (fun b hc => by
      cases b with
      | false => exact sat_ofTEq_innerD16 hE hI hW1 hL hAx
      | true => exact hLaw hc)
    (fun _ => keepsEff_ofTEqD16 hE hI hW1 hL)
    (fun b hc => by
      cases b with
      | false => exact EqSemD16.ofTEq_detSound hE hI hW1 hL
      | true => exact hDet hc)
    (fun b hc => by
      cases b with
      | false => exact EqSemD16.ofTEq_unif hE hI hW1
      | true => exact hU hc)
    (fun b _ => by
      cases b with
      | false => exact EqSemD16.Unif.unifN (EqSemD16.ofTEq_unif hE hI hW1)
      | true => exact EqSemD16.pool_unifN T hE hI hW1 hL) h

theorem CDerOnD16.proof_eq_sound_teq {R : Bool → CRuleD16 → Prop} {j : CEqJD16 T}
    (h : CDerOnD16 Sg 𝓔 Ax R (j.judg false)) : j.Holds (EqSemD16.ofTEq T hE hI hW1) :=
  CDerOnD16.eq_sound_of hE hI hW1 hL hSg (EffGensD16.std hE hI hW1 hL hSg 𝓔)
    (EqSemD16.ofTEq T hE hI hW1) (sat_ofTEq_innerD16 hE hI hW1 hL hAx)
    (fun _ => keepsEff_ofTEqD16 hE hI hW1 hL) (fun _ => EqSemD16.ofTEq_detSound hE hI hW1 hL)
    (fun _ => EqSemD16.ofTEq_unif hE hI hW1)
    (fun _ => EqSemD16.Unif.unifN (EqSemD16.ofTEq_unif hE hI hW1)) h

theorem CDerOnD16.proof_safe_any {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.Safe :=
  (CDerOnD16.valid_of hE hI hW1 hL hSg (EffGensD16.std hE hI hW1 hL hSg 𝓔)
    (EqSemD16.ofTEq T hE hI hW1) (fun _ => sat_ofTEq_innerD16 hE hI hW1 hL hAx)
    (fun _ => keepsEff_ofTEqD16 hE hI hW1 hL) (fun _ => EqSemD16.ofTEq_detSound hE hI hW1 hL)
    (fun _ => EqSemD16.ofTEq_unif hE hI hW1)
    (fun _ => EqSemD16.Unif.unifN (EqSemD16.ofTEq_unif hE hI hW1)) h).1

end Ref

end SSA
