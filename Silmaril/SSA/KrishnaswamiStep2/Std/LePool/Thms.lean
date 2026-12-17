module

public import Silmaril.SSA.KrishnaswamiRunOrder.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LePool.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

variable {R : Bool → CRuleD16 → Prop}

/-- **A derived `r ≤ r'`, with the laws of threads and locks, on runs**: `r` and `r'` are valid,
and `r` is below `r'` on runs at each part of the precondition.  The hypotheses are those of (T2)
(`CEq.sound_std_seg`). -/
theorem CLe.poolLeAt_std (hA1 : ∀ b, ¬ R b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAtR r r' P :=
  RunOrder.SC.Std.ceqReg_poolEq_le_iff.1 (CEq.sound_std_seg hA1 hDet hU (j := .reg L (CTm.choice r r') r' P) h)

/-- **A derived `r ≤ r'`, with no law of threads and locks, on runs**: `r` and `r'` are valid, and
`r` is below `r'` on runs at each part of the precondition.  `hA1`: `R` has not the rule
`acquire₁`. -/
theorem CLe.poolLeAt_std_inner (hA1 : ∀ b, ¬ R b .acquire1)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAtR r r' P :=
  RunOrder.SC.Std.ceqReg_poolEq_le_iff.1 (CEq.sound_std_inner hA1 (j := .reg L (CTm.choice r r') r' P) h)

/-- **A derived `r ≤ r'`, with the laws of threads and locks**: `r` and `r'` are valid, and `r`
is below `r'` as pools at each part of the precondition, in the order of four clauses.  The
hypotheses are those of (T2) (`CEq.sound_std_seg`). -/
theorem CLe.poolLeAtS_std (hA1 : ∀ b, ¬ R b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := CLe.poolLeAt_std hA1 hDet hU h
  exact ⟨hv, hv', hp.poolLeAt⟩

/-- **A derived `r ≤ r'`, with no law of threads and locks**: `r` and `r'` are valid, and `r` is
below `r'` as pools at each part of the precondition, in the order of four clauses.  `hA1`: `R` has
not the rule `acquire₁`. -/
theorem CLe.poolLeAtS_std_inner (hA1 : ∀ b, ¬ R b .acquire1)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := CLe.poolLeAt_std_inner hA1 h
  exact ⟨hv, hv', hp.poolLeAt⟩

end SC.Std

end SSA.Vff77e904
