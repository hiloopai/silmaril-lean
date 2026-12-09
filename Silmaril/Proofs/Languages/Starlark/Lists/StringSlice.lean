module

public import Silmaril.Languages.Starlark.Lists.StringSlice.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.StringSlice

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.StringSlice
open Silmaril.Languages.Starlark.Functions.Builtins (ofStringBytes_observation)

private theorem bounds_eq {size start stop stride out} (ran : Bounds size start stop stride out) :
    normalizeStringSlice size start stop stride = out := by
  cases ran with
  | stepFault step => simp [normalizeStringSlice, step, bind, Except.bind]
  | zero step z => simp [normalizeStringSlice, step, z, bind, Except.bind] <;> rfl
  | startFault step nz start => simp [normalizeStringSlice, step, nz, start, bind, Except.bind]
  | stopFault step nz start stop => simp [normalizeStringSlice, step, nz, start, stop, bind, Except.bind]
  | ready step nz start stop => simp [normalizeStringSlice, step, nz, start, stop, bind, Except.bind, pure, Except.pure]

private theorem bounds_total (size start stop stride) :
    Bounds size start stop stride (normalizeStringSlice size start stop stride) := by
  cases step : stringSliceInteger .sliceStrideType .stringSliceStrideOverflow stride with
  | error => exact bounds_eq (.stepFault step) ▸ Bounds.stepFault step
  | ok v =>
    by_cases nz : v.getD 1 ≠ 0
    · cases lo : stringSliceInteger .sliceStartType .stringSliceStartOverflow start with
      | error => exact bounds_eq (.startFault step nz lo) ▸ Bounds.startFault step nz lo
      | ok _ =>
        cases hi : stringSliceInteger .sliceStopType .stringSliceStopOverflow stop with
        | error => exact bounds_eq (.stopFault step nz lo hi) ▸ Bounds.stopFault step nz lo hi
        | ok _ => exact bounds_eq (.ready step nz lo hi) ▸ Bounds.ready step nz lo hi
    · have z := Classical.not_not.mp nz
      exact bounds_eq (.zero step z) ▸ Bounds.zero step z

theorem bounds_iff (size : Nat) (start stop stride : Value) (out : Except Error RangeValue) :
    Bounds size start stop stride out ↔ normalizeStringSlice size start stop stride = out :=
  ⟨bounds_eq, fun eq => eq ▸ bounds_total size start stop stride⟩

private def emit (span : RangeValue) (field : UInt8 × Nat) : Option UInt8 :=
  if OnStride span field.2 then some field.1 else none

private theorem selects_eq {span candidates out} (ran : Selects span candidates out) :
    candidates.filterMap (emit span) = out := by
  induction ran with
  | done => rfl
  | keep yes _ ih => simp [emit, yes, ih]
  | skip no _ ih => simp [emit, no, ih]

private theorem selects_total (span : RangeValue) (candidates : List (UInt8 × Nat)) :
    Selects span candidates (candidates.filterMap (emit span)) := by
  induction candidates with
  | nil => exact .done
  | cons field rest ih =>
    obtain ⟨byte, index⟩ := field
    by_cases h : OnStride span index
    · simpa [emit, h] using Selects.keep h ih
    · simpa [emit, h] using Selects.skip h ih

private theorem sliceFields_eq (bytes : List UInt8) (span : RangeValue) :
    sliceFields bytes span = ((if span.step > 0 then bytes.zipIdx else bytes.zipIdx.reverse).filterMap (emit span)) := by
  by_cases h : span.step > 0
  · simp only [sliceFields, h, ite_true]
    congr 1
    funext field
    simp [emit, OnStride, h]
  · simp only [sliceFields, h, ite_false, List.filterMap_reverse]
    congr 2
    funext field
    simp [emit, OnStride, h]

theorem selects_iff (source : List UInt8) (span : RangeValue) (fields : List UInt8) :
    Selects span (if span.step > 0 then source.zipIdx else source.zipIdx.reverse) fields ↔
      sliceFields source span = fields := by
  rw [sliceFields_eq]
  exact ⟨selects_eq, fun eq => eq ▸ selects_total span _⟩

private theorem slices_eq {state source start stop stride out} (ran : Slices state source start stop stride out) :
    (fromExcept (readStringSlice source start stop stride) : Meaning Value) state = out := by
  cases ran with
  | invalid bounds => simp [readStringSlice, bounds_eq bounds, bind, Except.bind, fromExcept]; rfl
  | selected bounds picks =>
    simp [readStringSlice, bounds_eq bounds, bind, Except.bind, pure, Except.pure, fromExcept,
      sliceFields_eq, selects_eq picks]
    rfl

theorem slices_iff (state : State) (source : Array UInt8) (start stop stride : Value) (out : Outcome Value) :
    Slices state source start stop stride out ↔
      (fromExcept (readStringSlice source start stop stride) : Meaning Value) state = out := by
  refine ⟨slices_eq, ?_⟩
  intro observed
  have bounds := bounds_total source.size start stop stride
  cases h : normalizeStringSlice source.size start stop stride with
  | error error =>
    have ran := Slices.invalid (state := state) (source := source) (h ▸ bounds)
    exact ((slices_eq ran).symm.trans observed) ▸ ran
  | ok offsets =>
    have ran := Slices.selected (state := state) (source := source) (h ▸ bounds) (selects_total offsets _)
    exact ((slices_eq ran).symm.trans observed) ▸ ran

theorem slices_bytes {state source start stop stride result final}
    (ran : Slices state source start stop stride (.ok result final)) :
    final = state ∧ ∃ offsets bytes,
      Bounds source.size start stop stride (.ok offsets) ∧
      Selects offsets (if offsets.step > 0 then source.toList.zipIdx else source.toList.zipIdx.reverse) bytes ∧
      result.stringBytes? = some bytes.toArray := by
  cases ran with
  | selected bounds selected => exact ⟨rfl, _, _, bounds, selected, ofStringBytes_observation _⟩

theorem concatenateStringBytes_exact (left right : Array UInt8) (state : State) :
    match concatenateStringBytes left right state with
    | .ok value final => final = state ∧ left.size + right.size ≤ sequenceSizeLimit ∧
        value.stringBytes? = some (left ++ right)
    | .error error final => final = state ∧ sequenceSizeLimit < left.size + right.size ∧
        error = .sequenceSizeLimit (left.size + right.size) := by
  by_cases h : left.size + right.size ≤ sequenceSizeLimit
  · have computed : concatenateStringBytes left right state = .ok (Value.ofStringBytes (left ++ right)) state := by
      simp [concatenateStringBytes, checkSequenceSize, h, bind, Except.bind, pure, Except.pure, fromExcept] <;> rfl
    rw [computed]
    exact ⟨rfl, h, ofStringBytes_observation _⟩
  · have computed : concatenateStringBytes left right state = .error (.sequenceSizeLimit (left.size + right.size)) state := by
      simp [concatenateStringBytes, checkSequenceSize, h, bind, Except.bind, fromExcept] <;> rfl
    rw [computed]
    exact ⟨rfl, Nat.lt_of_not_ge h, rfl⟩

end Silmaril.Proofs.Languages.Starlark.Lists.StringSlice
