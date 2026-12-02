module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer.Defs

/-! Bounded typed BUFFER/ZSTD streams with caller-ordered dictionary appends. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer

open Arrow.Writer (ColumnValues)
open Values.Delta.Writer (Input)
open Zstd.Writer (Policy)

inductive Error where
  | planning (cause : Values.Delta.Writer.Error)
  | encoding (cause : Zstd.Writer.Error)
  | readback (cause : Many.OpenError)
  | readbackFrame (ordinal offset : Nat) (cause : Zstd.Delta.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open Values.Delta.Writer.Internal (FramePlan)
open Zstd.Writer.Internal (assembleFrames logicalLimits)
open Many.Writer.Internal (Budget)

def planningLimits (limits : Limits) : Values.Delta.Limits :=
  ⟨logicalLimits limits.zstd, limits.deltas⟩

abbrev framePlan := Compressed.Delta.Writer.framePlan

def assemble (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (bases : List (Int × ColumnValues)) (plans : List FramePlan) (budget : Budget) : Except Error KBytes :=
  (assembleFrames limits.zstd policy fields (Compressed.Delta.Writer.orderedFrames bases plans)
    budget.work).mapError .encoding

abbrev profile (limits : Limits) : Compressed.Delta.Writer.Profile Error Zstd.Error where
  logical := planningLimits limits
  openSchema := Stream.Internal.openWith (Zstd.Internal.readNormalizedSchema limits.zstd.body.schemaNameBytes)
    limits.zstd.typed.stream
  read := Zstd.Delta.read limits
  planningError := .planning
  readbackError := .readback
  frameError := .readbackFrame
  mismatch := .readbackMismatch

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  Compressed.Delta.Writer.Readback (profile limits) input wire

def emitChecked (limits : Limits) (policy : Policy) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} :=
  Compressed.Delta.Writer.emitChecked (profile limits) (assemble limits policy) input

end Internal

/-- Emit full typed bases, caller-ordered append and record frames, and exact V5 EOS. -/
def emit (limits : Limits) (policy : Policy) (input : Input) : Except Error KBytes :=
  Compressed.Delta.Writer.emit (Internal.profile limits) (Internal.assemble limits policy) input

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer
