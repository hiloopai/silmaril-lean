module

public import Silmaril.SSA.HavocValidity.Defs
public import Silmaril.SSA.ContextsComparison.FreeGuard.Thms
public import Silmaril.SSA.DeterministicRule.Thms

/-!
# Concurrent L1 at the standard model

These corollaries of Neel Krishnaswami's inner law theorem and the
Silmaril havoc comparisons use the original observations. See the
[release guide](../../../docs/projects/compilers/ssa-v2/release.md).
-/

public section

namespace SSA.HavocValidity

open Ref SSA.Std ContextsComparison
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {f : SEOp}

/-- Exchange for read, write, allocation and choice. -/
theorem exchange (hf : f ≠ .free) : ValidPlacement A f .before :=
  fun e r hd pre hs ht => Motion.standard_commute hf e hd pre r hs ht

/-- Absorption of an earlier reset, including across free. -/
theorem absorption (f : SEOp) : ValidPlacement A f .both :=
  fun e r hd pre hs ht => Motion.standard_past e hd pre r hs ht

/-- A precise one-cell reset beside a distinct cell to be freed
already separates the orders in an open pool. -/
theorem free_fails : ¬ ValidPlacement ℕ .free .before := fun h =>
  FreeGuard.not_poolEq (h .unit FreeGuard.suffix FreeGuard.precise FreeGuard.independent
    (ActionRules.sound (ActionRules.of_pinned FreeGuard.typed.1)).valid.1
    (ActionRules.sound (ActionRules.of_pinned FreeGuard.typed.2)).valid.1).2

/-- Exactly which primitives satisfy exchange uniformly on standard
heaps over ℕ. Individual exchanges with free may still hold. -/
theorem exchange_iff (f : SEOp) : ValidPlacement ℕ f .before ↔ f ≠ .free :=
  ⟨by rintro h rfl; exact free_fails h, exchange (A := ℕ) (f := f)⟩

/-- Include the generic ghost laws, the original heap axioms and the
two §4.8 rules. Given the side conditions of an inner law, validity of
both endpoints is necessary and sufficient for the joint observation. -/
theorem inner_iff {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr A).parts Γ k}
    {s t : CTm (thr A) Γ k .reg} {P : CAssn (thr A) Γ}
    (law : CLaw (eff A) (ActionRules.Laws A) (fun j => j.Valid (effSem A)) false L s t P) :
    TEqAt L s t P ∧ PoolEqAt s t P ↔ CValidReg L s P ∧ CValidReg L t P :=
  ⟨fun h => ⟨h.1.valid_left, h.1.valid_right⟩, fun h =>
    let eq := teqAt_of_law equivariant noInvent Heap.w1 localAct (locksPrecise_of_precise thr_precise)
      w2 ActionRules.valid_law law h.1 h.2
    ⟨eq, DeterministicRule.pool_of_typed equivariant noInvent Heap.w1 localAct eq⟩⟩

end SSA.HavocValidity
