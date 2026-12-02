module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Defs

/-! Emit bounded flat typed BUFFER/ZSTD streams with caller-ordered full
replacements, appends and records. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer

open Arrow.Writer (ColumnValues)
open Values.Writer (observeBase)
open Values.Replacement (Event)
open Values.Replacement.Writer (Input)
open Zstd.Writer (Policy)

inductive Error where
  | planning (cause : Values.Replacement.Writer.Error)
  | encoding (cause : Zstd.Writer.Error)
  | readback (cause : Many.OpenError)
  | readbackFrame (ordinal offset : Nat) (cause : Replacement.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open Many.Writer.Internal (Budget schemaFrameWithFeatures)
open Values.Replacement.Writer.Internal (Cursor FramePlan prepare checkSteps)
open Values.Writer.Internal (fragment)
open Zstd.Writer.Internal (assembleFramesUsing logicalLimits)

def planningLimits (limits : Limits) : Values.Replacement.Limits :=
  ⟨logicalLimits limits.zstd, limits.updates, limits.decodedEntries, limits.generations⟩

def schemaSize (fields : List MixedValueField) : Nat :=
  Compressed.Writer.schemaSize fields + 8

def schemaFrame (fields : List MixedValueField) : KBytes :=
  schemaFrameWithFeatures [1, 2] (fields.map fragment)

def framePlan : FramePlan → Bool × Compressed.Writer.FramePlan
  | .dictionary id update values => (update == .append, .base id values)
  | .record plan => (false, .record plan)

def assemble (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (bases : List (Int × ColumnValues)) (plans : List FramePlan) (budget : Budget) : Except Error KBytes :=
  (assembleFramesUsing limits.zstd policy fields (schemaSize fields) (fun () => schemaFrame fields)
    (Compressed.Writer.orderedFramesUsing bases plans framePlan) budget.work).mapError .encoding

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (bases : List (Int × ColumnValues)) (cursor : Cursor input.fields)
      (checked : List (Event × FramePlan)) (budget : Budget),
    prepare (planningLimits limits) input = .ok (bases, cursor) ∧
    checkSteps (planningLimits limits) cursor input.steps = .ok (checked, budget) ∧
    Replacement.read limits wire =
      .ok ⟨true, true, input.fields, bases.map observeBase, checked.map Prod.fst, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (policy : Policy) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} :=
  match prepared : prepare (planningLimits limits) input with
  | .error cause => .error (.planning cause)
  | .ok (bases, cursor) =>
    match validated : checkSteps (planningLimits limits) cursor input.steps with
    | .error cause => .error (.planning cause)
    | .ok (checked, budget) => do
      let wire ← assemble limits policy input.fields bases (checked.map Prod.snd) budget
      match opened : Replacement.read limits wire with
      | .error cause => throw (.readback cause)
      | .ok observed =>
        if let .failed ordinal offset cause := observed.termination then
          throw (.readbackFrame ordinal offset cause)
        else
          let expected : Trace :=
            ⟨true, true, input.fields, bases.map observeBase, checked.map Prod.fst, .eos (wire.len - 8)⟩
          if exact : observed = expected then
            return ⟨wire, bases, cursor, checked, budget, prepared, validated, opened.trans (congrArg Except.ok exact)⟩
          else throw .readbackMismatch

end Internal

/-- Emit bases in the supplied order, then the caller's steps. The Schema
advertises BUFFER/ZSTD bodies and support for full replacements. -/
def emit (limits : Limits) (policy : Policy) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits policy input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer
