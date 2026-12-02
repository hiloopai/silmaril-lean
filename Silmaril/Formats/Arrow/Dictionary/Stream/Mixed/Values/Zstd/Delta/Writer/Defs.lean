module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Defs

/-! Bounded typed BUFFER/ZSTD streams with caller-ordered dictionary appends. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer

open Arrow.Writer (ColumnValues)
open Values.Delta (Event)
open Values.Delta.Writer (Input)
open Values.Writer (observeBase)
open Zstd.Writer (Policy)
open Compressed.Writer (schemaSize)

inductive Error where
  | planning (cause : Values.Delta.Writer.Error)
  | encoding (cause : Zstd.Writer.Error)
  | readback (cause : Many.OpenError)
  | readbackFrame (ordinal offset : Nat) (cause : Zstd.Delta.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open Values.Delta.Writer.Internal (Cursor FramePlan prepare checkStepsWithBudget)
open Zstd.Writer.Internal (assembleFrames logicalLimits)
open Many.Writer.Internal (Budget)

def planningLimits (limits : Limits) : Values.Delta.Limits :=
  ⟨logicalLimits limits.zstd, limits.deltas⟩

def framePlan : FramePlan → Bool × Compressed.Writer.FramePlan
  | .append id values => (true, .base id values)
  | .record plan => (false, .record plan)

def assemble (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (bases : List (Int × ColumnValues)) (plans : List FramePlan) (budget : Budget) : Except Error KBytes :=
  (assembleFrames limits.zstd policy fields
    ((bases.map fun (id, values) => (false, .base id values)) ++ plans.map framePlan)
    budget.work).mapError .encoding

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (ordered : List (Int × ColumnValues)) (cursor : Cursor input.fields)
      (checked : List (Event × FramePlan)) (budget : Budget),
    prepare (planningLimits limits) input = .ok (ordered, cursor) ∧
    checkStepsWithBudget (planningLimits limits).many cursor input.steps = .ok (checked, budget) ∧
    Stream.Internal.openWith (Zstd.Internal.readNormalizedSchema limits.zstd.body.schemaNameBytes)
      limits.zstd.typed.stream wire = .ok (schemaSize input.fields, (true, input.fields)) ∧
    Zstd.Delta.read limits wire =
      .ok ⟨input.fields, ordered.map observeBase, checked.map Prod.fst, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (policy : Policy) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} := do
  let logical := planningLimits limits
  match prepared : prepare logical input with
  | .error cause => throw (.planning cause)
  | .ok (ordered, cursor) =>
    match validated : checkStepsWithBudget logical.many cursor input.steps with
    | .error cause => throw (.planning cause)
    | .ok (checked, budget) => do
      let wire ← assemble limits policy input.fields ordered (checked.map Prod.snd) budget
      match schema : Stream.Internal.openWith (Zstd.Internal.readNormalizedSchema limits.zstd.body.schemaNameBytes)
          limits.zstd.typed.stream wire with
      | .error cause => throw (.readback (.frame cause))
      | .ok header =>
        if exactHeader : header = (schemaSize input.fields, (true, input.fields)) then
          match checkedRead : Zstd.Delta.read limits wire with
          | .error cause => throw (.readback cause)
          | .ok trace =>
            if let .failed ordinal offset cause := trace.termination then
              throw (.readbackFrame ordinal offset cause)
            else
              let expected : Trace :=
                ⟨input.fields, ordered.map observeBase, checked.map Prod.fst, .eos (wire.len - 8)⟩
              if exact : trace = expected then
                return ⟨wire, ordered, cursor, checked, budget, prepared, validated,
                  schema.trans (congrArg Except.ok exactHeader), checkedRead.trans (congrArg Except.ok exact)⟩
              else throw .readbackMismatch
        else throw .readbackMismatch

end Internal

/-- Emit full typed bases, caller-ordered append and record frames, and exact V5 EOS. -/
def emit (limits : Limits) (policy : Policy) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits policy input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer
