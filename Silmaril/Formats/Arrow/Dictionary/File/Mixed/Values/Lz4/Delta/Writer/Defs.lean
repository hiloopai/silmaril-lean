module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer.Defs

/-! Canonical indexed BUFFER/LZ4_FRAME files with typed append-only dictionary updates. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Writer

open Stream.Mixed.Values (Batch)
open Stream.Mixed.Values.Lz4.Writer (Policy)
open Values.Delta.Writer (Input)
open Lz4.Writer.Internal (Assembly)

inductive Error where
  | planning (cause : Values.Delta.Writer.Error)
  | encoding (cause : Lz4.Writer.Error)
  | readback (cause : Delta.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open Stream.Mixed.Signed.Writer.Internal (RecordPlan)
open Stream.Mixed.Values.Lz4.Writer.Internal (logicalLimits)
open File.Many.Writer.Internal (streamLimits)
open _root_.Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Internal (codec profile)

def planningLimits (limits : Limits) : Values.Delta.Limits :=
  Compressed.Delta.Writer.planningLimits limits.typed
    (logicalLimits { typed := streamLimits limits.typed.many, body := limits.body }) limits.body.expandedBytes

abbrev writerProfile (limits : Limits) :
    Compressed.Delta.Writer.Profile Lz4.Internal.Allowance BodyCompression.Lz4Frame.Expanded
      Stream.Mixed.Values.Lz4.Error Delta.OpenError Error where
  decoder := profile limits
  typed := limits.typed
  logical := planningLimits limits
  readIndex := Lz4.Delta.readIndex limits
  planningError := .planning
  readbackError := .readback
  mismatch := .readbackMismatch

def prepare (limits : Limits) (input : Input) : Except Error (List RecordPlan × Nat) :=
  Compressed.Delta.Writer.prepare (writerProfile limits) input

def assemble (limits : Limits) (policy : Policy) (input : Input) (plans : List RecordPlan)
    (work : Nat) : Except Error Assembly :=
  (Lz4.Writer.Internal.assembleUsing (codec limits) policy input.fields
    (input.updates.map fun update => (update.id, update.delta, update.values)) plans work).mapError .encoding

abbrev LayoutMatches {limits : Limits} {wire : KBytes} (index : Index limits wire) (plan : Assembly) :=
  Compressed.Delta.Writer.LayoutMatches index plan

abbrev MetadataWire (limits : Limits) (input : Input) (wire : KBytes) (plan : Assembly) :=
  Compressed.Delta.Writer.MetadataWire (profile limits) limits.typed input wire plan

abbrev UpdatesWire {limits : Limits} {wire : KBytes} (input : Input) (index : Index limits wire) (plan : Assembly) :=
  Compressed.Delta.Writer.UpdatesWire input index (Lz4.BodyWire (codec limits)) plan

abbrev RecordsWire {limits : Limits} {wire : KBytes} (index : Index limits wire) (plan : Assembly)
    (batches : List Batch) :=
  Compressed.Delta.Writer.RecordsWire index (Lz4.BodyWire (codec limits)) plan batches

def Readback (limits : Limits) (policy : Policy) (input : Input) (wire : KBytes) : Prop :=
  Compressed.Delta.Writer.Readback (writerProfile limits) (assemble limits policy) input wire

def emitChecked (limits : Limits) (policy : Policy) (input : Input) :
    Except Error {wire : KBytes // Readback limits policy input wire} :=
  Compressed.Delta.Writer.emitChecked (writerProfile limits) (assemble limits policy) input

end Internal

/-- Write full bases, ordered dictionary appends and ordered records. All
record indices address the final dictionaries in dictionary-footer order. -/
def emit (limits : Limits) (policy : Policy) (input : Input) : Except Error KBytes :=
  Compressed.Delta.Writer.emit (Internal.writerProfile limits) (Internal.assemble limits policy) input

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Writer
