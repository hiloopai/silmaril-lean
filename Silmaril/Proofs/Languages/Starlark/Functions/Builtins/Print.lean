module

public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Thms
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Print

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions (Actual)
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Functions.Builtins.Print

theorem binds_iff (seen : Option (Array UInt8)) (keywords : List (String × Value)) (out : Except Fault (Array UInt8)) :
    Binds seen keywords out ↔ bindSeparator seen keywords = out := by
  constructor
  · intro ran
    induction ran with
    | done => rfl
    | unknown bad => simp [bindSeparator, bad]
    | duplicate => simp [bindSeparator]
    | type bad => simp [bindSeparator, bad]
    | found good _ ih => simpa [bindSeparator, good] using ih
  · intro eq
    subst out
    induction keywords generalizing seen with
    | nil => exact .done
    | cons item rest ih =>
      rcases item with ⟨name, value⟩
      by_cases notSep : name ≠ "sep"
      · simpa [bindSeparator, notSep] using (Binds.unknown (seen := seen) (value := value) (rest := rest) notSep)
      · have isSep : name = "sep" := Decidable.byContradiction notSep
        subst name
        cases seen with
        | some bytes => simpa [bindSeparator] using (Binds.duplicate (prior := bytes) (value := value) (rest := rest))
        | none =>
          cases eq : value.stringBytes? with
          | none => simpa [bindSeparator, eq] using (Binds.type (rest := rest) eq)
          | some bytes => simpa [bindSeparator, eq] using (Binds.found eq (ih (some bytes)))

theorem prepares_iff (heap : Heap) (actual : Actual) (out : Except Fault (Array UInt8)) :
    Prepares heap actual out ↔ prepare heap actual = out := by
  have bindEq {result} (h : Binds none actual.keywords result) := (binds_iff ..).mp h
  have scan {sep result} (h : AggregateRuns heap .repr aggregateRenderWork (schedule sep actual.positional) [] result) :=
    (aggregateRuns_iff ..).mp h
  constructor
  · intro h
    cases h with
    | bindError bound => simp [prepare, bindEq bound, bind, Except.bind]
    | tooMany bound over => simp [prepare, bindEq bound, over, bind, Except.bind]
    | renderError bound fits runs =>
      simp [prepare, bindEq bound, Nat.not_lt.mpr fits, scan runs, bind, Except.bind, Except.mapError]
    | render bound fits runs =>
      simp [prepare, bindEq bound, Nat.not_lt.mpr fits, scan runs, bind, Except.bind, Except.mapError]
  · intro eq
    subst out
    cases binding : bindSeparator none actual.keywords with
    | error error =>
      simpa [prepare, binding, bind, Except.bind] using
        (Prepares.bindError (heap := heap) ((binds_iff ..).mpr binding))
    | ok sep =>
      have bound : Binds none actual.keywords (.ok sep) := (binds_iff ..).mpr binding
      by_cases over : argumentLimit < actual.positional.length
      · simpa [prepare, binding, over, bind, Except.bind] using
          (Prepares.tooMany (heap := heap) bound over)
      · have fits := Nat.le_of_not_gt over
        cases result : scanAggregate heap .repr aggregateRenderWork (schedule sep actual.positional) [] with
        | error error =>
          simpa [prepare, binding, over, result, bind, Except.bind, Except.mapError] using
            (Prepares.renderError bound fits ((aggregateRuns_iff ..).mpr result))
        | ok pieces =>
          simpa [prepare, binding, over, result, bind, Except.bind, Except.mapError] using
            (Prepares.render bound fits ((aggregateRuns_iff ..).mpr result))

theorem pack_ok (pieces : List FormatPiece) (bytes : Array UInt8) :
    pack pieces = .ok bytes ↔ (pieces.map quoteInputSize).sum ≤ aggregateRenderWork ∧
      (pieces.flatMap FormatPiece.contents).length ≤ sequenceSizeLimit ∧
      bytes = (pieces.flatMap FormatPiece.contents).toArray := by
  have sizes : (pieces.map FormatPiece.size).sum = (pieces.flatMap FormatPiece.contents).length := by
    simp only [List.length_flatMap, ← formatPiece_size_eq_length]
  rw [pack, sizes]
  by_cases quoteWork : (pieces.map quoteInputSize).sum ≤ aggregateRenderWork
  · by_cases fits : (pieces.flatMap FormatPiece.contents).length ≤ sequenceSizeLimit
    · simp only [Nat.not_lt.mpr quoteWork, ite_false, quoteWork, true_and, checkSequenceSize, fits,
        ite_true, Except.mapError, Except.map, Except.ok.injEq, eq_comm]
    · simp only [Nat.not_lt.mpr quoteWork, ite_false, checkSequenceSize, fits, Except.mapError,
        Except.map, reduceCtorEq, false_and, and_false]
  · simp [Nat.lt_of_not_ge quoteWork, quoteWork]

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Print
