module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.Defs

/-! Emit bounded flat typed BUFFER/ZSTD streams with caller-ordered full
replacements, appends and records. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer

open Arrow.Writer (ColumnValues)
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

open Many.Writer.Internal (Budget)
open Values.Replacement.Writer.Internal (FramePlan)
open Zstd.Writer.Internal (assembleFramesUsing logicalLimits)

def planningLimits (limits : Limits) : Values.Replacement.Limits :=
  ⟨logicalLimits limits.zstd, limits.updates, limits.decodedEntries, limits.generations⟩

abbrev schemaSize := Compressed.Replacement.Writer.schemaSize
abbrev schemaFrame := Compressed.Replacement.Writer.schemaFrame
abbrev framePlan := Compressed.Replacement.Writer.framePlan

def assemble (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (bases : List (Int × ColumnValues)) (plans : List FramePlan) (budget : Budget) : Except Error KBytes :=
  (assembleFramesUsing limits.zstd policy fields (schemaSize fields) (fun () => schemaFrame fields)
    (Compressed.Replacement.Writer.orderedFrames bases plans) budget.work).mapError .encoding

abbrev profile (limits : Limits) : Compressed.Replacement.Writer.Profile Error Zstd.Error where
  logical := planningLimits limits
  read := Replacement.read limits
  planningError := .planning
  readbackError := .readback
  frameError := .readbackFrame
  mismatch := .readbackMismatch

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  Compressed.Replacement.Writer.Readback (profile limits) input wire

def emitChecked (limits : Limits) (policy : Policy) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} :=
  Compressed.Replacement.Writer.emitChecked (profile limits) (assemble limits policy) input

end Internal

/-- Emit bases in the supplied order, then the caller's steps. The Schema
advertises BUFFER/ZSTD bodies and support for full replacements. -/
def emit (limits : Limits) (policy : Policy) (input : Input) : Except Error KBytes :=
  Compressed.Replacement.Writer.emit (Internal.profile limits) (Internal.assemble limits policy) input

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer
