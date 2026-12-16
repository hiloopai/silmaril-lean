module

public import Silmaril.Calculi.SSABridge.Dataflow.Defs

/-! # Typing, purity and the native LetCase inclusion -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Dataflow

open Isotope SSABridge.Dataflow
open Morphism.CaseIter (embed)

variable {P E : Type} (a : Plan P E)

theorem case_typed : LetCase.LocallyNameless.HasType (Op (sig P E)) .nil β a.caseCode B := by
  induction a with
  | input b => cases b <;> exact .bv
  | node _ _ _ ia ib | fork _ _ _ ia ib => exact .op (.pair ia ib)
  | request _ _ ia => exact .op ia
  | share _ _ ia => exact .let₁ ia (.op (.pair .bv .bv))

theorem embed_case : embed a.caseCode = toIter a.source := by
  induction a with
  | input b => cases b <;> rfl
  | node f _ _ ia ib | fork f _ _ ia ib =>
    exact congrArg (LetIter.LocallyNameless.Tm.op (.pure f)) (congrArg₂ LetIter.LocallyNameless.Tm.pair ia ib)
  | request e _ ia => exact congrArg (LetIter.LocallyNameless.Tm.op (.imp (Action.read e))) ia
  | share f _ ia => exact congrArg (fun t => t.let₁ (.op (.pure f) (.pair (.bv 0) (.bv 0)))) ia

theorem source_pure (h : a.pure) : ∃ v : SSA.Tm (sig P E) .pure Γ A, v.up = a.source := by
  induction a with
  | input b =>
    cases b
    · exact ⟨.var .z, SSA.Tm.up.eq_1 _⟩
    · exact ⟨.var (.s .z), SSA.Tm.up.eq_1 _⟩
  | node f _ _ ia ib | fork f _ _ ia ib =>
    obtain ⟨v, hv⟩ := ia (Bool.and_eq_true_iff.mp h).1
    obtain ⟨w, hw⟩ := ib (Bool.and_eq_true_iff.mp h).2
    refine ⟨.pop f (.pair v w), ?_⟩
    simp only [SSA.Tm.up, Plan.source, hv, hw]
  | request => cases h
  | share f _ ia =>
    obtain ⟨v, hv⟩ := ia h
    refine ⟨.let_ v (.pop (S := sig P E) f (.pair (.var .z) (.var .z))), ?_⟩
    simp only [SSA.Tm.up, Plan.source, hv]

theorem par_pure (h : a.pure) : Parallel.Pure false a.parCode := by
  induction a with
  | input b => cases b <;> exact .bv
  | node _ _ _ ia ib => exact .op rfl (.pair (ia (Bool.and_eq_true_iff.mp h).1) (ib (Bool.and_eq_true_iff.mp h).2))
  | fork _ _ _ ia ib => exact .op rfl (.par (ia (Bool.and_eq_true_iff.mp h).1) (ib (Bool.and_eq_true_iff.mp h).2))
  | request => cases h
  | share _ _ ia => exact .let₁ (ia h) (.op rfl (.pair .bv .bv))

end Silmaril.Calculi.SSABridge.Proofs.Dataflow
