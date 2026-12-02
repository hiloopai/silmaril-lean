module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Defs

/-! Shared planning and readback for bounded compressed replacement streams. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer

open Arrow.Writer (ColumnValues)
open Values.Writer (observeBase)
open Values.Replacement (Event)
open Values.Replacement.Writer (Input)

open Many.Writer.Internal (Budget schemaFrameWithFeatures)
open Values.Replacement.Writer.Internal (Cursor FramePlan prepare checkSteps)
open Values.Writer.Internal (fragment)

abbrev Assemble (ε : Type) :=
  List MixedValueField → List (Int × ColumnValues) → List FramePlan → Budget → Except ε KBytes

structure Profile (ε κ : Type) where
  logical : Values.Replacement.Limits
  read : KBytes → Except Many.OpenError (Trace κ)
  planningError : Values.Replacement.Writer.Error → ε
  readbackError : Many.OpenError → ε
  frameError : Nat → Nat → Replacement.Error κ → ε
  mismatch : ε

variable {ε κ : Type}

def schemaSize (fields : List MixedValueField) : Nat :=
  Compressed.Writer.schemaSize fields + 8

def schemaFrame (fields : List MixedValueField) : KBytes :=
  schemaFrameWithFeatures [1, 2] (fields.map fragment)

def framePlan : FramePlan → Bool × Compressed.Writer.FramePlan
  | .dictionary id update values => (update == .append, .base id values)
  | .record plan => (false, .record plan)

def orderedFrames (bases : List (Int × ColumnValues)) (plans : List FramePlan) :
    List (Bool × Compressed.Writer.FramePlan) :=
  Compressed.Writer.orderedFramesUsing bases plans framePlan

def Readback (profile : Profile ε κ) (input : Input) (wire : KBytes) : Prop :=
  ∃ (bases : List (Int × ColumnValues)) (cursor : Cursor input.fields)
      (checked : List (Event × FramePlan)) (budget : Budget),
    prepare profile.logical input = .ok (bases, cursor) ∧
    checkSteps profile.logical cursor input.steps = .ok (checked, budget) ∧
    profile.read wire =
      .ok ⟨true, true, input.fields, bases.map observeBase, checked.map Prod.fst, .eos (wire.len - 8)⟩

def emitChecked [DecidableEq κ] (profile : Profile ε κ) (assemble : Assemble ε) (input : Input) :
    Except ε {wire : KBytes // Readback profile input wire} :=
  match prepared : prepare profile.logical input with
  | .error cause => .error (profile.planningError cause)
  | .ok (bases, cursor) =>
    match validated : checkSteps profile.logical cursor input.steps with
    | .error cause => .error (profile.planningError cause)
    | .ok (checked, budget) => do
      let wire ← assemble input.fields bases (checked.map Prod.snd) budget
      match opened : profile.read wire with
      | .error cause => throw (profile.readbackError cause)
      | .ok observed =>
        if let .failed ordinal offset cause := observed.termination then
          throw (profile.frameError ordinal offset cause)
        else
          let expected : Trace κ :=
            ⟨true, true, input.fields, bases.map observeBase, checked.map Prod.fst, .eos (wire.len - 8)⟩
          if exact : observed = expected then
            return ⟨wire, bases, cursor, checked, budget, prepared, validated, opened.trans (congrArg Except.ok exact)⟩
          else throw profile.mismatch

def emit [DecidableEq κ] (profile : Profile ε κ) (assemble : Assemble ε) (input : Input) : Except ε KBytes :=
  (emitChecked profile assemble input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer
