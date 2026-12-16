module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqPool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolUnifEq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqTEqSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqSound.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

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

/-- **A judgement derived with the rules `R` has its meaning, with equality at a type for the
equations at the flag `false` and the equality of pools for those at `true`.**  The equality of
pools is to satisfy the laws, where `R true` has the rule `law`, and to have what the rules `det`
and `fix-unif` ask, where `R true` has them.  It is not asked to keep the predicates of effects.
Nothing is asked for the rule `fix-unif` for names (`fixUnifN`): the equality of pools has what it
asks (`EqSem.pool_unifN`).  Nothing is asked for the rules of `R false`: equality at a type has
what every rule asks. -/
theorem CDerOn.sem_pool {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.pool T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) :
    j.Sem ((EqSem.ofTEq T hE hI hW1).pick (EqSem.pool T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  CDerOn.proof_sem_pool hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU h

/-- **(T2) for equality at a type.**  An equation derived with no law of threads, with any rules,
holds of equality at a type. -/
theorem CDerOn.eq_sound_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ T}
    (h : CDerOn Sg 𝓔 Ax R (j.judg false)) : j.Holds (EqSem.ofTEq T hE hI hW1) :=
  CDerOn.proof_eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx h

/-- An equation between regions derived with no law of threads, with any rules: the denotations
of its two sides are equal at the type, at each part of the precondition. -/
theorem CDerOn.teqAt_inner {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ ξ l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.eqReg false L r r' P)) : TEqAt L r r' P :=
  (ceqReg_ofTEq_iff_teqAt hE hI hW1).1
    (CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx (j := .reg L r r' P) h)

/-- **(T2) for pools, with no law of threads.**  An equation derived with no law of threads, with
any rules, `eq-effect`, `det` and `fix-unif` too, holds of the equality of pools: it holds of
equality at a type, and then (P7). -/
theorem CDerOn.eq_sound_pool_inner {R : Bool → CRuleD16 → Prop} {j : CEqJ T}
    (h : CDerOn Sg 𝓔 Ax R (j.judg false)) : j.Holds (EqSem.pool T hE hI hW1 hL) :=
  CEqJ.holds_pool_of_teq hE hI hW1 hL (CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx h)

/-- An equation between regions derived with no law of threads, with any rules: both sides are
valid, and their pools show the same at each part of the precondition. -/
theorem CDerOn.poolEqAt_inner {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ ξ l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P :=
  have ht := CDerOn.teqAt_inner hE hI hW1 hL hSg h𝓔 hAx h
  ⟨ht.valid_left, ht.valid_right, ht.poolEqAt hE hI hW1 hL⟩

/-- **(T2) for pools, with the laws of threads.**  An equation at the flag `true` that is derived
with the rules `R` holds of the equality of pools, if the equality of pools satisfies the laws,
where `R true` has the rule `law`, and has what `det` and `fix-unif` ask, where `R true` has
them.  The derivation may use the rules `eq-effect`, and under them, at the flag `false`, any
rule, `det` and `fix-unif` too: nothing is asked for the rules of `R false`.  At the flag `true`
it may use the rule `fix-unif` for names (`fixUnifN`) with no hypothesis (decision 46). -/
theorem CDerOn.eq_sound_pool_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.pool T hE hI hW1 hL).Unif) {j : CEqJ T}
    (h : CDerOn Sg 𝓔 Ax R (j.judg true)) : j.Holds (EqSem.pool T hE hI hW1 hL) := by
  have := CDerOn.sem_pool hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU h
  cases j <;> exact this

/-- **(T1), with any rules.**  A judgement derived with any rules is safe: the equality at the
flag `false` is equality at a type, which has what every rule asks. -/
theorem CDerOn.safe_any {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.Safe :=
  CDerOn.proof_safe_any hE hI hW1 hL hSg h𝓔 hAx h

end Ref

end SSA.Designated
