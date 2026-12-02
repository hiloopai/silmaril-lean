module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer.Defs

/-! Bounded typed BUFFER/LZ4_FRAME streams with caller-ordered dictionary appends. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Writer

open Arrow.Writer (ColumnValues)
open Values.Delta.Writer (Input)
open Lz4.Writer (Policy)

inductive Error where
  | planning (cause : Values.Delta.Writer.Error)
  | encoding (cause : Lz4.Writer.Error)
  | readback (cause : Many.OpenError)
  | readbackFrame (ordinal offset : Nat) (cause : Lz4.Delta.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open Values.Delta.Writer.Internal (FramePlan)
open Lz4.Writer.Internal (assembleFrames logicalLimits)
open Many.Writer.Internal (Budget)

def planningLimits (limits : Limits) : Values.Delta.Limits :=
  ⟨logicalLimits limits.lz4, limits.deltas⟩

def assemble (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (bases : List (Int × ColumnValues)) (plans : List FramePlan) (budget : Budget) : Except Error KBytes :=
  (assembleFrames limits.lz4 policy fields (Compressed.Delta.Writer.orderedFrames bases plans)
    budget.work).mapError .encoding

abbrev profile (limits : Limits) : Compressed.Delta.Writer.Profile Error Lz4.Error where
  logical := planningLimits limits
  openSchema := Stream.Internal.openWith readMixedValueLz4Schema limits.lz4.typed.stream
  read := Lz4.Delta.read limits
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

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Writer
