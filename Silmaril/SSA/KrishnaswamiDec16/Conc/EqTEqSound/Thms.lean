module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqPool.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnifEq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqTEqSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqSound.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# (T2) for pools, through equality at a type
(notes/concurrent/theorems.md (T2), (T4), (D12); decision 23 of notes/lab-assertions-fork.md §9)

The equality of pools does not keep the predicates of effects (`Conc/EqPoolNoEff.lean`), so (T2)
is not proved of it alone where a rule `eq-effect` is used.  The equation of a rule `eq-effect` is
at the flag `false`: it is derived with no law of threads.  So soundness is at two equalities,
equality at a type for the equations at `false` and the equality of pools for those at `true`
(`EqSem.pick`), and only the first is asked to keep the predicates of effects, which it does
(`keepsEff_ofTEq`).  Equality at a type is included in the equality of pools ((P7),
`CEqJ.holds_pool_of_teq`).  The predicates of effects are those of the model (`EffSem.std`).

The hypothesis `hAx` is that the two sides of each axiom are equal at the type when they are valid.

* `CDerOn.eq_sound_teq`: **(T2) for `≈_T`**: an equation derived with no law of threads, with any
  rules, `eq-effect`, `det` and `fix-unif` too, holds of equality at a type.
  `CDerOn.teqAt_inner`: for regions.
* `CDerOn.eq_sound_pool_inner`: **(T2) for pools, with no law of threads**: such an equation
  holds of the equality of pools.  Nothing is asked of pools.
  `CDerOn.poolEqAt_inner`: for regions: both sides are valid and their pools show the same.
* `CDerOn.sem_pool`: a judgement derived with the rules `R` has its meaning at the two equalities,
  if the equality of pools satisfies the laws, where `R true` has the rule `law`, and has what
  `det` and `fix-unif` ask, where `R true` has them.  Nothing is asked for the rules of
  `R false`, the rules of the typings and of the equations with no law of threads: there the
  equality is equality at a type.
* `CDerOn.eq_sound_pool_thr`: **(T2) for pools, with the laws of threads**: so an equation at the
  flag `true` holds of the equality of pools.  The derivation may use the rules `eq-effect`.
* `CDerOn.safe_any`: (T1): a judgement derived with any rules is safe.
-/

@[expose] public section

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

/-- **A judgement derived with the rules `R` has its meaning, with equality at a type for the
equations at the flag `false` and the equality of pools for those at `true`.**  The equality of
pools is to satisfy the laws, where `R true` has the rule `law`, and to have what the rules `det`
and `fix-unif` ask, where `R true` has them.  It is not asked to keep the predicates of effects.
Nothing is asked for the rule `fix-unif` for names (`fixUnifN`): the equality of pools has what it
asks (`EqSem.pool_unifN`).  Nothing is asked for the rules of `R false`: equality at a type has
what every rule asks. -/
theorem CDerOnD16.sem_pool {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) :
    j.Sem ((EqSemD16.ofTEq T hE hI hW1).pick (EqSemD16.pool T hE hI hW1 hL))
      (EffSemD16.std hE hI hW1 hL) :=
  CDerOnD16.proof_sem_pool hE hI hW1 hL hSg hAx hLaw hDet hU h

/-- **(T2) for equality at a type.**  An equation derived with no law of threads, with any rules,
holds of equality at a type. -/
theorem CDerOnD16.eq_sound_teq {R : Bool → CRuleD16 → Prop} {j : CEqJD16 T}
    (h : CDerOnD16 Sg 𝓔 Ax R (j.judg false)) : j.Holds (EqSemD16.ofTEq T hE hI hW1) :=
  CDerOnD16.proof_eq_sound_teq hE hI hW1 hL hSg hAx h

/-- An equation between regions derived with no law of threads, with any rules: the denotations
of its two sides are equal at the type, at each part of the precondition. -/
theorem CDerOnD16.teqAt_inner {R : Bool → CRuleD16 → Prop} {r r' : CTmD16 T Γ l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.eqReg false L r r' P)) : TEqAtD16 L r r' P :=
  (ceqReg_ofTEq_iff_teqAtD16 hE hI hW1).1
    (CDerOnD16.eq_sound_teq hE hI hW1 hL hSg hAx (j := .reg L r r' P) h)

/-- **(T2) for pools, with no law of threads.**  An equation derived with no law of threads, with
any rules, `eq-effect`, `det` and `fix-unif` too, holds of the equality of pools: it holds of
equality at a type, and then (P7). -/
theorem CDerOnD16.eq_sound_pool_inner {R : Bool → CRuleD16 → Prop} {j : CEqJD16 T}
    (h : CDerOnD16 Sg 𝓔 Ax R (j.judg false)) : j.Holds (EqSemD16.pool T hE hI hW1 hL) :=
  CEqJD16.holds_pool_of_teq hE hI hW1 hL (CDerOnD16.eq_sound_teq hE hI hW1 hL hSg hAx h)

/-- An equation between regions derived with no law of threads, with any rules: both sides are
valid, and their pools show the same at each part of the precondition. -/
theorem CDerOnD16.poolEqAt_inner {R : Bool → CRuleD16 → Prop} {r r' : CTmD16 T Γ l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.eqReg false L r r' P)) :
    CValidRegD16 L r P ∧ CValidRegD16 L r' P ∧ PoolEqAtD16 r r' P :=
  have ht := CDerOnD16.teqAt_inner hE hI hW1 hL hSg hAx h
  ⟨ht.valid_left, ht.valid_right, ht.poolEqAt hE hI hW1 hL⟩

/-- **(T2) for pools, with the laws of threads.**  An equation at the flag `true` that is derived
with the rules `R` holds of the equality of pools, if the equality of pools satisfies the laws,
where `R true` has the rule `law`, and has what `det` and `fix-unif` ask, where `R true` has
them.  The derivation may use the rules `eq-effect`, and under them, at the flag `false`, any
rule, `det` and `fix-unif` too: nothing is asked for the rules of `R false`.  At the flag `true`
it may use the rule `fix-unif` for names (`fixUnifN`) with no hypothesis (decision 46). -/
theorem CDerOnD16.eq_sound_pool_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {j : CEqJD16 T}
    (h : CDerOnD16 Sg 𝓔 Ax R (j.judg true)) : j.Holds (EqSemD16.pool T hE hI hW1 hL) := by
  have := CDerOnD16.sem_pool hE hI hW1 hL hSg hAx hLaw hDet hU h
  cases j <;> exact this

/-- **(T1), with any rules.**  A judgement derived with any rules is safe: the equality at the
flag `false` is equality at a type, which has what every rule asks. -/
theorem CDerOnD16.safe_any {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.Safe :=
  CDerOnD16.proof_safe_any hE hI hW1 hL hSg hAx h

end Ref

end SSA
