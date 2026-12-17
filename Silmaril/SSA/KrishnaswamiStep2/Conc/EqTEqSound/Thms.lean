module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqPool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolUnifEq.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqLaw.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EqTEqSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqSound.lean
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
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemSeg ((EqSem.ofTEq T hE hI hW1).pick (Designated.SC.EqSem.pool T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  CDerOn.proof_sem_poolS hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU h

/-- **(T2) for equality at a type.**  An equation derived with no law of threads, with any rules,
holds of equality at a type. -/
theorem CDerOn.eq_sound_teq {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Ref.CEqJ.judg false j)) : j.Holds (EqSem.ofTEq T hE hI hW1) :=
  CDerOn.proof_eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx hA1 h

/-- An equation between regions derived with no law of threads, with any rules: the denotations
of its two sides are equal at the type, at each part of the precondition. -/
theorem CDerOn.teqAt_inner {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {r r' : CTm T Γ ξ l .reg}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) : TEqAt L r r' P :=
  (ceqReg_ofTEq_iff_teqAt hE hI hW1).1
    (CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx hA1 (j := .reg L r r' P) h)

/-- **(T2) for pools, with no law of threads.**  An equation derived with no law of threads, with
any rules, `eq-effect`, `det` and `fix-unif` too, holds of the equality of pools: it holds of
equality at a type, and then (P7). -/
theorem CDerOn.eq_sound_poolS_inner {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Ref.CEqJ.judg false j)) : j.Holds (Designated.SC.EqSem.pool T hE hI hW1 hL) :=
  Designated.Ref.CEqJ.holds_pool_of_teq hE hI hW1 hL (CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx hA1 h)

/-- An equation between regions derived with no law of threads, with any rules: both sides are
valid, and their pools show the same at each part of the precondition. -/
theorem CDerOn.poolEqAtS_inner {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {r r' : CTm T Γ ξ l .reg}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P :=
  have ht := CDerOn.teqAt_inner hE hI hW1 hL hSg h𝓔 hAx hA1 h
  ⟨ht.valid_left, ht.valid_right, ht.poolEqAt hE hI hW1 hL⟩

theorem CDerOn.eq_sound_poolS_thr {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Ref.CEqJ.judg true j)) : j.Holds (Designated.SC.EqSem.pool T hE hI hW1 hL) := by
  have := CDerOn.sem_poolS hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU h
  cases j <;> exact this

/-- **(T1), with any rules.**  A judgement derived with any rules is safe: the equality at the
flag `false` is equality at a type, which has what every rule asks. -/
theorem CDerOn.safe_any {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SafeByThread :=
  CDerOn.proof_safe_any hE hI hW1 hL hSg h𝓔 hAx hA1 h

end Ref

end SSA.Vff77e904
