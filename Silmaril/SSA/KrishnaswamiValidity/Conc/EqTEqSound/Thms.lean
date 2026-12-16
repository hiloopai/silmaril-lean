module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.EqTEqSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqSound.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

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

/-- **A judgement derived with the rules `R` has its meaning, with equality at a type for the
equations at the flag `false` and the equality of pools for those at `true`.**  The equality of
pools is to satisfy the laws, where `R true` has the rule `law`, and to have what the rules `det`
and `fix-unif` ask, where `R true` has them.  It is not asked to keep the predicates of effects.
Nothing is asked for the rule `fix-unif` for names (`fixUnifN`): the equality of pools has what it
asks (`EqSem.pool_unifN`).  Nothing is asked for the rules of `R false`: equality at a type has
what every rule asks. -/
theorem Graded.CDerOn.sem_pool {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R j) :
    j.Sem ((EqSemD16.ofTEq T hE hI hW1).pick (EqSemD16.pool T hE hI hW1 hL))
      (EffSemD16.std hE hI hW1 hL) :=
  Graded.CDerOn.proof_sem_pool hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU h

/-- **(T2) for equality at a type.**  An equation derived with no law of threads, with any rules,
holds of equality at a type. -/
theorem Graded.CDerOn.eq_sound_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ9BA T}
    (h : Graded.CDerOn Sg 𝓔 Ax R (j.judgGraded false)) : j.Holds (EqSemD16.ofTEq T hE hI hW1) :=
  Graded.CDerOn.proof_eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx h

/-- An equation between regions derived with no law of threads, with any rules: the denotations
of its two sides are equal at the type, at each part of the precondition. -/
theorem Graded.CDerOn.teqAt_inner {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ ξ l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.eqReg false L r r' P)) : TEqAt9BA L r r' P :=
  (ceqReg_ofTEq_iff_teqAt9BA hE hI hW1).1
    (Graded.CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx (j := .reg L r r' P) h)

/-- **(T2) for pools, with no law of threads.**  An equation derived with no law of threads, with
any rules, `eq-effect`, `det` and `fix-unif` too, holds of the equality of pools: it holds of
equality at a type, and then (P7). -/
theorem Graded.CDerOn.eq_sound_pool_inner {R : Bool → CRuleD16 → Prop} {j : CEqJ9BA T}
    (h : Graded.CDerOn Sg 𝓔 Ax R (j.judgGraded false)) : j.Holds (EqSemD16.pool T hE hI hW1 hL) :=
  CEqJ9BA.holds_pool_of_teq hE hI hW1 hL (Graded.CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx h)

/-- An equation between regions derived with no law of threads, with any rules: both sides are
valid, and their pools show the same at each part of the precondition. -/
theorem Graded.CDerOn.poolEqAt_inner {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ ξ l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.eqReg false L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolEqAt9BA r r' P :=
  have ht := Graded.CDerOn.teqAt_inner hE hI hW1 hL hSg h𝓔 hAx h
  ⟨ht.valid_left, ht.valid_right, ht.poolEqAt hE hI hW1 hL⟩

/-- **(T2) for pools, with the laws of threads.**  An equation at the flag `true` that is derived
with the rules `R` holds of the equality of pools, if the equality of pools satisfies the laws,
where `R true` has the rule `law`, and has what `det` and `fix-unif` ask, where `R true` has
them.  The derivation may use the rules `eq-effect`, and under them, at the flag `false`, any
rule, `det` and `fix-unif` too: nothing is asked for the rules of `R false`.  At the flag `true`
it may use the rule `fix-unif` for names (`fixUnifN`) with no hypothesis (decision 46). -/
theorem Graded.CDerOn.eq_sound_pool_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {j : CEqJ9BA T}
    (h : Graded.CDerOn Sg 𝓔 Ax R (j.judgGraded true)) : j.Holds (EqSemD16.pool T hE hI hW1 hL) := by
  have := Graded.CDerOn.sem_pool hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU h
  cases j <;> exact this

/-- **(T1), with any rules.**  A judgement derived with any rules is safe: the equality at the
flag `false` is equality at a type, which has what every rule asks. -/
theorem Graded.CDerOn.safe_any {R : Bool → CRuleD16 → Prop} {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.Safe :=
  Graded.CDerOn.proof_safe_any hE hI hW1 hL hSg h𝓔 hAx h

end Ref

end SSA
