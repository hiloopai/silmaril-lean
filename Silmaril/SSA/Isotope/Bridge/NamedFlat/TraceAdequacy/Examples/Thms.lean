module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Examples.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Loop

/-! # The exact trace language of the compiled poll loop -/

public section
namespace Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy.Examples

open Normalization Normalization.Examples Normalization.Institution
open Silmaril.Semantics.NondeterministicTrace

/-- Every finite path takes some number of back edges followed by
exactly one stop. The first back edge changes the returned bit. -/
theorem exact_words (v : Result Sorts) (w : Log) :
    (v, w) ∈ (targetOp (I := port) Log (normalize admitted).val logger initial).outcomes ↔
      ∃ k, v = result k ∧ w = word k :=
  Proofs.exact_words v w

/-- The same language describes the native positional Kleisli arrow. -/
theorem arrow_words (v : Result Sorts) (w : Log) :
    (v, w) ∈ (denoteAt logger.instructions (normalize admitted).val.typed.erase initial).outcomes ↔
      ∃ k, v = result k ∧ w = word k := by
  have h := exact_words v w
  rw [targetOp_eq] at h
  exact h

/-- The independent mutable least solution has exactly the same outcomes. -/
theorem least_words (v : Result Sorts) (w : Log) :
    (v, w) ∈ sourceLeast (TraceView.finite Log) (logFailure Log) admitted logger initial .unit ↔
      ∃ k, v = result k ∧ w = word k := by
  rw [← source_adequacy]
  change (v, w) ∈ (sourceOp Log admitted logger initial).outcomes ↔ _
  rw [normalize_op, exact_words]

theorem no_swapped_word (k : Nat) : stop * back ≠ word k := by
  intro h
  have bad := congrArg FreeMonoid.toList h
  cases k <;> simp [word, stop, back, FreeMonoid.toList_mul] at bad

example : (result 1, back * stop) ∈ (sourceOp Log admitted logger initial).outcomes := by
  rw [normalize_op, exact_words]
  exact ⟨1, rfl, rfl⟩

example (v : Result Sorts) :
    (v, stop * back) ∉ (denoteAt logger.instructions (normalize admitted).val.typed.erase initial).outcomes := by
  rw [arrow_words]
  rintro ⟨k, _, swapped⟩
  exact no_swapped_word k swapped

end Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy.Examples
