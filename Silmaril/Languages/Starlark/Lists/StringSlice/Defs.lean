module

public import Silmaril.Languages.Starlark.Lists.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.StringSlice

/-- An in-bounds index on the appropriate side of the exclusive stop, at a
whole number of strides from the start. Candidates are visited in stride order. -/
@[expose] def OnStride (span : RangeValue) (offset : Nat) : Prop :=
  let index : Int := offset
  if span.step > 0 then
    span.start ≤ index ∧ index < span.stop ∧ (index - span.start) % span.step = 0
  else
    span.stop < index ∧ index ≤ span.start ∧ (span.start - index) % (-span.step) = 0

instance (span : RangeValue) (index : Nat) : Decidable (OnStride span index) := by
  by_cases h : span.step > 0 <;> simp only [OnStride, h, ite_true, ite_false] <;> infer_instance

inductive Selects (span : RangeValue) : List (UInt8 × Nat) → List UInt8 → Prop where
  | done : Selects span [] []
  | keep {byte index rest out} : OnStride span index → Selects span rest out →
      Selects span ((byte, index) :: rest) (byte :: out)
  | skip {byte index rest out} : ¬ OnStride span index → Selects span rest out →
      Selects span ((byte, index) :: rest) out

/-- Independent validation path: step (including zero), then start, then stop.
A failure never reaches the byte selection. -/
inductive Bounds (size : Nat) (start stop stride : Value) : Except Error RangeValue → Prop where
  | stepFault {error} : stringSliceInteger .sliceStrideType .stringSliceStrideOverflow stride = .error error →
      Bounds size start stop stride (.error error)
  | zero {step} : stringSliceInteger .sliceStrideType .stringSliceStrideOverflow stride = .ok step →
      step.getD 1 = 0 → Bounds size start stop stride (.error .zeroSliceStride)
  | startFault {step error} : stringSliceInteger .sliceStrideType .stringSliceStrideOverflow stride = .ok step →
      step.getD 1 ≠ 0 → stringSliceInteger .sliceStartType .stringSliceStartOverflow start = .error error →
      Bounds size start stop stride (.error error)
  | stopFault {step lo error} : stringSliceInteger .sliceStrideType .stringSliceStrideOverflow stride = .ok step →
      step.getD 1 ≠ 0 → stringSliceInteger .sliceStartType .stringSliceStartOverflow start = .ok lo →
      stringSliceInteger .sliceStopType .stringSliceStopOverflow stop = .error error →
      Bounds size start stop stride (.error error)
  | ready {step lo hi} : stringSliceInteger .sliceStrideType .stringSliceStrideOverflow stride = .ok step →
      (nonzero : step.getD 1 ≠ 0) → stringSliceInteger .sliceStartType .stringSliceStartOverflow start = .ok lo →
      stringSliceInteger .sliceStopType .stringSliceStopOverflow stop = .ok hi →
      Bounds size start stop stride (.ok (normalizeSliceBounds size lo hi (step.getD 1) nonzero))

/-- No heap or binding change is possible once the operands have run. -/
inductive Slices (state : State) (source : Array UInt8) (start stop stride : Value) : Outcome Value → Prop where
  | invalid {error} : Bounds source.size start stop stride (.error error) →
      Slices state source start stop stride (.error error state)
  | selected {offsets fields} : Bounds source.size start stop stride (.ok offsets) →
      Selects offsets (if offsets.step > 0 then source.toList.zipIdx else source.toList.zipIdx.reverse) fields →
      Slices state source start stop stride (.ok (Value.ofStringBytes fields.toArray) state)

end Silmaril.Languages.Starlark.Lists.StringSlice
