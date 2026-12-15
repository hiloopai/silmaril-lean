module

public import Silmaril.Calculi.SSABridge.Labels.Thms
public import Silmaril.Calculi.SSABridge.Relational.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms
import Silmaril.Proofs.Calculi.SSABridge.LabelModel

/-! # Neel Krishnaswami's λ_lab relations and compiled λSSA returns -/

public section

namespace Silmaril.Calculi.SSABridge.Relational

open Isotope Isotope.Morphism.SSAIter

universe u

variable {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{u})
  {Γ K : SSA.Ctx S} {L M : S.LTy}

/-- An arbitrary region returns a value of the whole jump type at native exit zero. -/
theorem labelRegion_iff (r : SSA.Reg S Γ L) (d : I.ctx Γ) (l : Nat) (v : Value (Atom I)) :
    LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
      (labelRegion r) () l v () ↔
    l = 0 ∧ ∃ y, y ∈ I.interpL r d ∧ pack I L.erase y = v := by
  rw [labelRegion, region_iff I r.D, I.interp_D_reg]

/-- A label computation receives its argument in slot zero. -/
theorem labelArgument_iff (t : SSA.Lbl S Γ L M) (d : I.ctx Γ) (x : I.ty M.erase)
    (l : Nat) (v : Value (Atom I)) :
    LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I (M.erase :: Γ) (d, x)))
      (labelRegion t) () l v () ↔
    l = 0 ∧ ∃ y, y ∈ I.interpL t (d, x) ∧ pack I L.erase y = v := by
  rw [labelRegion, region_iff I t.D, I.interp_D_lbl]

theorem tag_decomposition (y : I.ty (SSA.lty K).erase) :
    ∃ (A : S.Ty) (i : SSA.Var K A) (v : I.ty A),
      pack I (SSA.lty K).erase y = recordTag (index i).val (pack I A v) :=
  Proofs.tag_decomposition I y

/-- Each finite λSSA return is a source jump with the same label and payload, and conversely. -/
theorem record_iff (r : SSA.Reg S Γ (SSA.lty K)) (d : I.ctx Γ) (l : Nat) (v : Value (Atom I)) :
    LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
      (recordRegion r) () l v () ↔
    l < K.length ∧ ∃ y, y ∈ I.interpL r d ∧ pack I (SSA.lty K).erase y = recordTag l v :=
  Proofs.record_iff I r d l v

/-- Numbered returns at all typed inputs characterize equality in the given relational model. -/
theorem record_interp_eq_iff (r t : SSA.Reg S Γ (SSA.lty K)) :
    I.interpL r = I.interpL t ↔ ∀ d l v,
      LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (recordRegion r) () l v () ↔
      LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (recordRegion t) () l v () :=
  Proofs.record_interp_eq_iff I r t

/-- Every source equation of regions preserves all numbered finite returns. -/
theorem leqv_record_iff {r t : SSA.Reg S Γ (SSA.lty K)} (h : SSA.LEqv r t)
    (d : I.ctx Γ) (l : Nat) (v : Value (Atom I)) :
    LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (recordRegion r) () l v () ↔
      LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (recordRegion t) () l v () :=
  (record_interp_eq_iff I r t).1 (I.sound_lab h) d l v

/-- Reindexing also preserves the numbered returns of a label record. -/
theorem subst_record_iff {Δ : SSA.Ctx S} (r : SSA.Reg S Γ (SSA.lty K)) (σ : SSA.Subst Γ Δ)
    (d : I.ctx Δ) (l : Nat) (v : Value (Atom I)) :
    LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Δ d))
        (recordRegion (r.subst σ)) () l v () ↔
      LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ (I.subst σ d)))
        (recordRegion r) () l v () := by
  rw [record_iff, record_iff, I.interpL_subst]
  rfl

end Silmaril.Calculi.SSABridge.Relational
