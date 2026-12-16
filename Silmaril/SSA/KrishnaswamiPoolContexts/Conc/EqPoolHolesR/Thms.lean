module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolContexts.Conc.EqPoolHolesR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHolesR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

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

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

/-- Two valid regions equal on runs are `≃` on runs at the type of the hole. -/
theorem _root_.SSA.Designated.SC.PoolEqAtR.equivR (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolEqAtR r r' P) :
    Pool.Fill.EquivR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  _root_.SSA.Designated.SC.PoolEqAtR.proof_equivR hv hv' h

section Holes

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hnb hL

/-- **(P6) for regions, for `out⁺`.**  Two valid regions equal on runs at each part of the precondition,
for every environment, are equal by programs with holes, for `out⁺`. -/
theorem _root_.SSA.Designated.SC.PoolEqAtR.ctxEqR (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolEqAtR r r' P) :
    Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Pool.Fill.ctxEqR hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) (Model.mt_not_blocked hnb) T.sem_smul hv.has hv'.has
    (PoolEqAtR.equivR hv hv' h)

/-- An equation that holds of the equality of pools on runs is an equality by programs with holes,
for `out⁺`. -/
theorem _root_.SSA.Designated.SC.CEqReg.ctxEqR (h : CEqReg (EqSem.poolR T hE hI hW1 hL) L r r' P) :
    Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := (ceqReg_poolR_iff hE hI hW1 hL).1 h
  exact PoolEqAtR.ctxEqR hE hI hW1 hnb hL hv hv' hp

end Holes

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hAx

/-- **A judgement derived with the rules `R` has its meaning, with equality at a type for the
equations at the flag `false` and the equality of pools on runs for those at `true`.**  As
`_root_.SSA.Lockset.Ref.CDerOn.sem_pool`, for `EqSem.poolR`: it is to satisfy the laws, where `R true` has the rule `law`, and
to have what the rules `det` and `fix-unif` ask, where `R true` has them.  Nothing is asked for the
rule `fix-unif` for names: the equality of pools on runs has what it asks (`EqSem.poolR_unifN`). -/
theorem _root_.SSA.Lockset.Ref.CDerOn.sem_poolR {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : _root_.SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R j) :
    j.Sem ((EqSem.ofTEq T hE hI hW1).pick (EqSem.poolR T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  _root_.SSA.Lockset.Ref.CDerOn.proof_sem_poolR hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU h

/-- **(T2) on runs, with the laws of threads.**  An equation at the flag `true` that is derived with
the rules `R` holds of the equality of pools on runs, under the hypotheses of `_root_.SSA.Lockset.Ref.CDerOn.sem_poolR`. -/
theorem _root_.SSA.Lockset.Ref.CDerOn.eq_sound_poolR_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif) {j : CEqJ T}
    (h : _root_.SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R (j.judg true)) : j.Holds (EqSem.poolR T hE hI hW1 hL) := by
  have := _root_.SSA.Lockset.Ref.CDerOn.sem_poolR hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU h
  cases j <;> exact this

section T3

variable [Nonempty T.Fml] (hnb : ∀ a w, I.mach.step a w ≠ some ∅)

include hnb

/-- **(T3) for `out⁺`, with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes, for `out⁺`. -/
theorem _root_.SSA.Lockset.Ref.CDerOn.ctxEqR_inner {R : Bool → CRuleD16 → Prop}
    (h : _root_.SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEqR hE hI hW1 hnb hL
    (_root_.SSA.Lockset.Ref.CDerOn.eq_sound_poolR_inner hE hI hW1 hnb hL hSg h𝓔 hAx (j := .reg L r r' P) h)

/-- **(T3) for `out⁺`, with the laws of threads**, under the hypotheses of `_root_.SSA.Lockset.Ref.CDerOn.sem_poolR`. -/
theorem _root_.SSA.Lockset.Ref.CDerOn.ctxEqR_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif)
    (h : _root_.SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEqR hE hI hW1 hnb hL
    (_root_.SSA.Lockset.Ref.CDerOn.eq_sound_poolR_thr hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU (j := .reg L r r' P) h)

end T3

end Ref

end SSA.Designated
