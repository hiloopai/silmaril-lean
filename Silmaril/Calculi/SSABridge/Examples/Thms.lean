module

public import Silmaril.Calculi.SSABridge.Labels.Thms
public import Silmaril.Calculi.SSABridge.Examples.Defs
public import Silmaril.Calculi.SSABridge.Regions.Thms
public import Silmaril.Calculi.SSABridge.Fragments.Thms

/-! # Binder order, feedback and annotation erasure -/

public section

namespace Silmaril.Calculi.SSABridge.Examples

open Isotope

variable {S : SSA.Sig}

theorem capture_code (A B C : S.Ty) :
    toIter (capture A B C) = .let₂ (.bv 1) (.pair (.bv 2) (.bv 1)) := rfl

theorem oneRetry_eval {α σ : Type} (A : S.Ty)
    (instr : Op S → Value α → σ → Value α → σ → Prop) (env : LambdaSSA.Semantics.Env α) (s : σ) :
    LambdaSSA.Semantics.Region.Eval instr env (toRegion (oneRetry A)) s 0 (env 0) s := by
  refine (toRegion_eval_iff _ (bound := fun i => env i.val) (fun _ => rfl)).2 ⟨rfl, ?_⟩
  exact .iter (.inl .unit) (.step (.case_inl .bv (.inr (.inr .unit)))
    (.done (.case_inr .bv (.inl .bv))))

theorem discardTag_same_code (A B : S.Ty) : toIter (discardTag A) = toIter (discardTag B) := rfl

theorem discardTag_distinct :
    discardTag (S := S) .unit ≠ discardTag (S := S) .zero := by
  intro h
  cases h

theorem older_code (A B : S.Ty) :
    labelCode (older A B) = .inl (.inr (.bv 0)) := by
  simp [labelCode, older, SSA.LTm.proj, SSA.LTm.D, SSA.Tm.subst₁, SSA.Tm.substTop,
    SSA.Tm.subst, SSA.Tm.up, SSA.Subst.cons, toIter, index]

theorem older_eval {α σ : Type} (A B : S.Ty)
    (instr : Op S → Value α → σ → Value α → σ → Prop) (env : LambdaSSA.Semantics.Env α) (s : σ) :
    LambdaSSA.Semantics.Region.Eval instr env (recordRegion (older A B)) s 1 (env 0) s := by
  refine (recordRegion_eval_iff _ (bound := fun i => env i.val) (fun _ => rfl)).2 ⟨by simp, ?_⟩
  rw [older_code]
  exact .inl (.inr .bv)

end Silmaril.Calculi.SSABridge.Examples
