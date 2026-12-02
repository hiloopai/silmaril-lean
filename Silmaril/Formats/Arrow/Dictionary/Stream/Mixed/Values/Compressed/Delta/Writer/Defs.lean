module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Defs

/-! Shared planning and checked readback for typed compressed append writers. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer

open Arrow.Writer (ColumnValues)
open Values.Delta (Event)
open Values.Delta.Writer (Input)
open Values.Delta.Writer.Internal (Cursor FramePlan prepare checkStepsWithBudget)
open Values.Writer (observeBase)
open Compressed.Writer (schemaSize)
open Many.Writer.Internal (Budget)

abbrev Assemble (ε : Type) :=
  List MixedValueField → List (Int × ColumnValues) → List FramePlan → Budget → Except ε KBytes

structure Profile (ε κ : Type) where
  logical : Values.Delta.Limits
  openSchema : KBytes → Except Stream.OpenError (Nat × (Bool × List MixedValueField))
  read : KBytes → Except Many.OpenError (Trace κ)
  planningError : Values.Delta.Writer.Error → ε
  readbackError : Many.OpenError → ε
  frameError : Nat → Nat → Compressed.Delta.Error κ → ε
  mismatch : ε

def framePlan : FramePlan → Bool × Compressed.Writer.FramePlan
  | .append id values => (true, .base id values)
  | .record plan => (false, .record plan)

def orderedFrames (bases : List (Int × ColumnValues)) (steps : List FramePlan) :
    List (Bool × Compressed.Writer.FramePlan) :=
  (bases.map fun (id, values) => (false, .base id values)) ++ steps.map framePlan

variable {ε κ : Type}

def Readback (profile : Profile ε κ) (input : Input) (wire : KBytes) : Prop :=
  ∃ (ordered : List (Int × ColumnValues)) (cursor : Cursor input.fields)
      (checked : List (Event × FramePlan)) (budget : Budget),
    prepare profile.logical input = .ok (ordered, cursor) ∧
    checkStepsWithBudget profile.logical.many cursor input.steps = .ok (checked, budget) ∧
    profile.openSchema wire = .ok (schemaSize input.fields, (true, input.fields)) ∧
    profile.read wire = .ok ⟨input.fields, ordered.map observeBase, checked.map Prod.fst, .eos (wire.len - 8)⟩

def emitChecked [DecidableEq κ] (profile : Profile ε κ) (assemble : Assemble ε) (input : Input) :
    Except ε {wire : KBytes // Readback profile input wire} := do
  match prepared : prepare profile.logical input with
  | .error cause => throw (profile.planningError cause)
  | .ok (ordered, cursor) =>
    match validated : checkStepsWithBudget profile.logical.many cursor input.steps with
    | .error cause => throw (profile.planningError cause)
    | .ok (checked, budget) => do
      let wire ← assemble input.fields ordered (checked.map Prod.snd) budget
      match schema : profile.openSchema wire with
      | .error cause => throw (profile.readbackError (.frame cause))
      | .ok header =>
        if exactHeader : header = (schemaSize input.fields, (true, input.fields)) then
          match checkedRead : profile.read wire with
          | .error cause => throw (profile.readbackError cause)
          | .ok trace =>
            if let .failed ordinal offset cause := trace.termination then
              throw (profile.frameError ordinal offset cause)
            else
              let expected : Trace κ :=
                ⟨input.fields, ordered.map observeBase, checked.map Prod.fst, .eos (wire.len - 8)⟩
              if exact : trace = expected then
                return ⟨wire, ordered, cursor, checked, budget, prepared, validated,
                  schema.trans (congrArg Except.ok exactHeader), checkedRead.trans (congrArg Except.ok exact)⟩
              else throw profile.mismatch
        else throw profile.mismatch

def emit [DecidableEq κ] (profile : Profile ε κ) (assemble : Assemble ε) (input : Input) : Except ε KBytes :=
  (emitChecked profile assemble input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer
