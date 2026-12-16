module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Std.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Std.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.EqTEqCtxR.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.UnitPredR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRThr.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {R : Bool → CRuleD16 → Prop}

/-- **(T2) at the standard model, for pools on runs, with the laws of threads and locks**, from
`hSat`: an equation derived with the rules `R` holds of the equality of pools on runs.  If `R true`
has the rule `det`, or `fix-unif`, the equality on runs is to have what the rule asks; nothing is
asked for the rules of `R false`, nor for `fix-unif` for names. -/
theorem CEq.sound_stdR (hSat : (poolEqR 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) true)
    (hDet : R true .det → (poolEqR 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEqR 𝔸).Unif) {j : CEqJ (thr 𝔸)}
    (h : _root_.SSA.Lockset.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg true)) : j.Holds (poolEqR 𝔸) :=
  _root_.SSA.Lockset.Ref.CDerOn.eq_sound_poolR_thr equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') (fun _ => hSat) hDet hU h

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

/-- A derived equation between regions of the standard model, with the laws of threads and locks:
both sides are valid, and their pools are equal on runs at each part of the precondition. -/
theorem CEq.poolEqAtR_std (hSat : (poolEqR 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) true)
    (hDet : R true .det → (poolEqR 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEqR 𝔸).Unif)
    (h : _root_.SSA.Lockset.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  ceqReg_poolEqR_iff.1 (CEq.sound_stdR hSat hDet hU (j := .reg L r r' P) h)

/-- (T3) for `out` at the standard model, for an equation between regions derived with the laws of
threads and locks, from the equality on runs: no program with holes that is safe at the type tells
the two regions apart by its `out`. -/
theorem CEq.ctxEq_stdR (hSat : (poolEqR 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) true)
    (hDet : R true .det → (poolEqR 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEqR 𝔸).Unif)
    (h : _root_.SSA.Lockset.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAtR_std hSat hDet hU h
  exact PoolEqAt.ctxEq equivariantD16 noInventD16 Heap.w1 localActD16 hv hv' hp.poolEqAt

/-- **(T3) for `out⁺` at the standard model**, for an equation between regions derived with the
laws of threads and locks: no program with holes that is safe at the type tells the two regions
apart, by its results, its divergence or its deadlocks. -/
theorem CEq.ctxEqR_std (hSat : (poolEqR 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) true)
    (hDet : R true .det → (poolEqR 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEqR 𝔸).Unif)
    (h : _root_.SSA.Lockset.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqR (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAtR_std hSat hDet hU h
  exact PoolEqAtR.ctxEqR equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 hv hv' hp

/-- **Contextual equivalence at the standard model, with the laws of threads and locks, from the
equality on runs**: an equation between regions derived with the rules `R`, in a context typed with
any rules, gives the same `out` of the two programs, and it is not a fault. -/
theorem CEq.out_ctx_stdR {R' : Bool → CRuleD16 → Prop}
    (hSat : (poolEqR 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) true)
    (hDet : R true .det → (poolEqR 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEqR 𝔸).Unif)
    {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
    {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}
    (h : _root_.SSA.Lockset.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : _root_.SSA.Lockset.Ref.CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  _root_.SSA.Lockset.Ref.CCtxDer.out_eq_of_eq_thrR equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (fun h hv hv' => teqAt_ax h hv hv') (eff_actValid 𝔸) (fun _ => hSat) hDet hU h hC γ hp hj

/-- **A derived `r ≤ r'`, with the laws of threads and locks, on runs**: `r` and `r'` are valid,
and `r` is below `r'` on runs at each part of the precondition. -/
theorem CLe.poolLeAtR_std (hSat : (poolEqR 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) true)
    (hDet : R true .det → (poolEqR 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEqR 𝔸).Unif)
    (h : _root_.SSA.Lockset.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAtR r r' P :=
  ceqReg_poolEqR_le_iff.1 (CEq.sound_stdR hSat hDet hU (j := .reg L (CTm.choice r r') r' P) h)

/-- **(d), for a derived equation, from the equality on runs.**  An equation between regions
derived with the laws of threads and locks keeps the predicates of the unit. -/
theorem CEq.unit_iff_stdR (hSat : (poolEqR 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) true)
    (hDet : R true .det → (poolEqR 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEqR 𝔸).Unif)
    (h : _root_.SSA.Lockset.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P :=
  CEqReg.unit_iffR equivariantD16 noInventD16 Heap.w1 localActD16
    (CEq.sound_stdR hSat hDet hU (j := .reg L r r' P) h) π

end SC.Std

end SSA.Designated
