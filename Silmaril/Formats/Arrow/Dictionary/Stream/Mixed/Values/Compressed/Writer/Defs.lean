module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs

/-! Shared physical and structural planning for typed compressed IPC writers. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Writer

open Arrow.Writer (ColumnValues)
open Many.Writer.Internal (Budget schemaFeatureExtra schemaFrameWithFeature)
open Signed.Writer.Internal (PhysicalColumn RecordPlan prepareRecordList)

def padded (size : Nat) : Nat := size + Arrow.Writer.padding size

inductive FramePlan where
  | base (id : Int) (values : ColumnValues)
  | record (plan : RecordPlan)

def FramePlan.layout : FramePlan → Nat × List FieldNode × List Nat
  | .base _ values => (values.length, [⟨values.length, values.nullCount⟩], values.bufferSizes)
  | .record plan => (plan.rows, plan.columns.map PhysicalColumn.node, plan.columns.flatMap PhysicalColumn.bufferSizes)

def FramePlan.buffers : FramePlan → List KBytes
  | .base _ values => values.emit
  | .record plan => plan.columns.flatMap PhysicalColumn.emit

def FramePlan.kindWith (delta : Bool) : FramePlan → BatchKind
  | .base id _ => .dictionary id delta
  | .record _ => .record

def FramePlan.kind : FramePlan → BatchKind := FramePlan.kindWith false

def orderedFramesUsing {α : Type} (bases : List (Int × ColumnValues)) (steps : List α)
    (framePlan : α → Bool × FramePlan) : List (Bool × FramePlan) :=
  (bases.map fun (id, values) => (false, .base id values)) ++ steps.map framePlan

/-- Shape checks price padded logical buffers. The codec pass checks the
original carrier's exact physical size separately. -/
def logicalLimits (limits : Values.Limits) (expanded descriptors : Nat) : Values.Limits :=
  { limits with
    stream.wireBytes := limits.stream.wireBytes + expanded
    stream.ipc.bodyBytes := expanded + 7 * descriptors }

def prepareRecords (limits : Values.Limits) (input : Values.Writer.Input) :
    Except Values.Writer.Error (List RecordPlan × Budget) := do
  let (initial, _) ← Values.Writer.Internal.prepareBases limits input
  (prepareRecordList limits (input.fields.map physical) input.records input.bases.length initial).mapError .shape

def schemaSize (fields : List MixedValueField) : Nat :=
  48 + Values.Writer.Internal.schemaPayloadSize fields + schemaFeatureExtra

def schemaFrame (fields : List MixedValueField) : KBytes :=
  schemaFrameWithFeature 2 (fields.map Values.Writer.Internal.fragment)

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Writer
