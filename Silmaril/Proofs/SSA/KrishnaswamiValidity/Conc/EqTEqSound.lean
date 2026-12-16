module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqSound.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hE hI hW1 hL hSg h𝓔 hAx

theorem Graded.CDerOn.proof_sem_pool {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R j) :
    j.Sem ((EqSemD16.ofTEq T hE hI hW1).pick (EqSemD16.pool T hE hI hW1 hL))
      (EffSemD16.std hE hI hW1 hL) :=
  Graded.CDerOn.sound ((EqSemD16.ofTEq T hE hI hW1).pick (EqSemD16.pool T hE hI hW1 hL)) hE hI hW1 hL hSg
    (Graded.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
    (fun b hc => by
      cases b with
      | false => exact Graded.sat_ofTEq_inner hE hI hW1 hL hAx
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

theorem Graded.CDerOn.proof_eq_sound_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ9BA T}
    (h : Graded.CDerOn Sg 𝓔 Ax R (j.judgGraded false)) : j.Holds (EqSemD16.ofTEq T hE hI hW1) :=
  Graded.CDerOn.eq_sound_of hE hI hW1 hL hSg (Graded.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
    (EqSemD16.ofTEq T hE hI hW1) (Graded.sat_ofTEq_inner hE hI hW1 hL hAx)
    (fun _ => keepsEff_ofTEqD16 hE hI hW1 hL) (fun _ => EqSemD16.ofTEq_detSound9BA hE hI hW1 hL)
    (fun _ => EqSemD16.ofTEq_unif hE hI hW1)
    (fun _ => EqSemD16.Unif.unifN (EqSemD16.ofTEq_unif hE hI hW1)) h

theorem Graded.CDerOn.proof_safe_any {R : Bool → CRuleD16 → Prop} {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.Safe :=
  (Graded.CDerOn.valid_of hE hI hW1 hL hSg (Graded.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
    (EqSemD16.ofTEq T hE hI hW1) (fun _ => Graded.sat_ofTEq_inner hE hI hW1 hL hAx)
    (fun _ => keepsEff_ofTEqD16 hE hI hW1 hL) (fun _ => EqSemD16.ofTEq_detSound9BA hE hI hW1 hL)
    (fun _ => EqSemD16.ofTEq_unif hE hI hW1)
    (fun _ => EqSemD16.Unif.unifN (EqSemD16.ofTEq_unif hE hI hW1)) h).1

end Ref

end SSA
