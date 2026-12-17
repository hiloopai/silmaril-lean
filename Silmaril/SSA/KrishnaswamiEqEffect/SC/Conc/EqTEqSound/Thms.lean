module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqSound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Conc.EqTEqSound

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EqTEqSound.lean`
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hAx

theorem CDerOn.sem_poolS {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemSeg ((EqSem.ofTEq T hE hI hW1).pick (Designated.SC.EqSem.pool T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  CDerOn.proof_sem_poolS hE hI hW1 hL hSg h𝓔 hAx hA1 hEE hLaw hDet hU h

theorem CDerOn.eq_sound_teq {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Ref.CEqJ.judg false j)) : j.Holds (EqSem.ofTEq T hE hI hW1) :=
  CDerOn.proof_eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx hA1 hEE h

theorem CDerOn.teqAt_inner {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) {r r' : CTm T Γ ξ l .reg}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) : TEqAt L r r' P :=
  (ceqReg_ofTEq_iff_teqAt hE hI hW1).1
    (CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 (j := .reg L r r' P) h)

theorem CDerOn.eq_sound_poolS_inner {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Ref.CEqJ.judg false j)) : j.Holds (Designated.SC.EqSem.pool T hE hI hW1 hL) :=
  Designated.Ref.CEqJ.holds_pool_of_teq hE hI hW1 hL (CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 h)

theorem CDerOn.poolEqAtS_inner {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) {r r' : CTm T Γ ξ l .reg}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P :=
  have ht := CDerOn.teqAt_inner hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 h
  ⟨ht.valid_left, ht.valid_right, ht.poolEqAt hE hI hW1 hL⟩

theorem CDerOn.eq_sound_poolS_thr {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Ref.CEqJ.judg true j)) : j.Holds (Designated.SC.EqSem.pool T hE hI hW1 hL) := by
  have := CDerOn.sem_poolS hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU h
  cases j <;> exact this

theorem CDerOn.safe_any {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SafeByThread :=
  CDerOn.proof_safe_any hE hI hW1 hL hSg h𝓔 hAx hA1 hEE h

end Ref

end SSA.Va743ddf4
