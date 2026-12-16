module

public import Silmaril.SSA.NativeEquations.Feedback.Defs
import Silmaril.Proofs.SSA.NativeEquations.Feedback

/-! # A strict square can commute even when a change of state emits a request -/

public section

namespace SSA.NativeEquations.Words

variable {P E : Type} (fs : List (P ⊕ E))
  {L K : Ctx (sig P E)} (x : Var L .unit) (y : Var K (.sum .unit .unit))

/-- The strict square commutes for every word, including effectful ones. -/
theorem square :
    Rgn.Eqv (send y (.case step (.inl (.var .z)) (.inr (calls fs).wk₁)))
      (send y (.let_ (calls fs) step.wk₁)) :=
  Proofs.square fs y

/-- Uniformity for this square holds precisely when the word has no requests. -/
theorem conclusion_iff :
    Rgn.Eqv (send x (source [] true)) (send x (changed fs)) ↔ visible fs = [] :=
  Proofs.conclusion_iff fs x

theorem pure_iff :
    (∃ v : Tm (sig P E) .pure [.unit] .unit, Eqv (calls fs) v.up) ↔ visible fs = [] :=
  Proofs.pure_iff fs

open Silmaril.Isotope Silmaril.Isotope.LetIter Silmaril.Isotope.LetIter.LocallyNameless

attribute [local instance] types effects

local notation "Γ₀" => (Silmaril.Isotope.Ctx.nil : Silmaril.Isotope.Ctx Empty (Silmaril.Ty Empty))
local notation "β₁" => (BoundCtx.nil.snoc U)

theorem native_square :
    Equiv false Γ₀ β₁ (.case nativeStep (.inl (.bv 0)) (.inr (nativeCalls fs).underBinder))
      (.let₁ (nativeCalls fs) nativeStep.underBinder) (.coprod U U) :=
  Proofs.native_square fs

theorem repaired_conclusion_iff :
    AbortEquiv false Γ₀ .nil (native [] true) (nativeChanged fs) U ↔ visible fs = [] :=
  Proofs.repaired_conclusion_iff fs

theorem exact_conclusion_iff :
    Equiv false Γ₀ .nil (native [] true) (nativeChanged fs) U ↔ visible fs = [] :=
  Proofs.exact_conclusion_iff fs

theorem repaired_pure_iff :
    (∃ v, Pure false v ∧ AbortEquiv false Γ₀ β₁ (nativeCalls fs) v U) ↔ visible fs = [] :=
  Proofs.repaired_pure_iff fs

theorem syntactic_iff :
    Pure false (nativeCalls (n := 1) fs) ↔ visible fs = [] :=
  Proofs.syntactic_iff fs

/-- On this family, purity up to λ_iter equations coincides with native
syntactic purity. The full equational theories may use arbitrary intermediates. -/
theorem purity_agrees :
    (∃ v : Tm (sig P E) .pure [.unit] .unit, Eqv (calls fs) v.up) ↔
      Pure false (nativeCalls (n := 1) fs) :=
  (pure_iff fs).trans (syntactic_iff fs).symm

/-- One observable action before a silent loop falsifies both conclusions.
The square still holds by `square` and `native_square`. -/
theorem request_counterexample (e : E) :
    ¬ Rgn.Eqv (send x (source [] true)) (send x (changed [Sum.inr e])) ∧
    ¬ AbortEquiv false Γ₀ .nil (native [] true) (nativeChanged [(Sum.inr e : P ⊕ E)]) U :=
  ⟨fun h => List.cons_ne_nil _ _ ((conclusion_iff [Sum.inr e] x).mp h),
    fun h => List.cons_ne_nil _ _ ((repaired_conclusion_iff [(Sum.inr e : P ⊕ E)]).mp h)⟩

end SSA.NativeEquations.Words
