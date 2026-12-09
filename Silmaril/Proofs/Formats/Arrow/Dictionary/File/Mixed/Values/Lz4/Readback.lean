module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Thms
import Silmaril.Formats.Arrow.Framing.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4

open Silmaril.Formats
open Silmaril.Formats.Arrow (Buffer Column FieldNode FileBlock Value)
open Silmaril.Formats.Arrow.Dictionary (BatchMessage DictionaryIndexType MixedValueField readLz4BatchMessage readMixedValueLz4Schema)
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame (Expanded)
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Internal
open Silmaril.Formats.Arrow.Dictionary.File.Many (narrow)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Bases Batch TypedColumn ObservedColumn
  arity baseField bufferIndex CellHasType ColumnWireUsing)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Internal (layoutFields bodyLimits workBeforeExpansion)

theorem expand_sound (limits : Limits) :
    Arrow.Dictionary.File.Mixed.Values.Compressed.ExpandSound (profile limits) (BodyWire limits) :=
  fun source expanded => Arrow.Dictionary.Stream.Mixed.Values.Lz4.Internal.expand_body_wire source expanded

theorem node_count (limits : Limits) :
    Arrow.Dictionary.File.Mixed.Values.Compressed.NodeCountSound (BodyWire limits) :=
  by
  intro input fields descriptor message allowance logical wire
  obtain ⟨_, _, _, fit, _⟩ := wire.original
  exact fit.1

theorem buffer_at {limits : Limits} {input : KBytes} {fields : List Arrow.Field}
    {frameLimits : Arrow.Dictionary.File.Limits} {descriptor : FileBlock}
    (block : Arrow.Dictionary.File.CheckedBlock frameLimits input descriptor readLz4BatchMessage)
    (source : input.wf = true) {allowance : Allowance} {logical : List Expanded}
    (wire : BodyWire limits input fields descriptor block.message allowance logical)
    {ordinal : Nat} {physical : Buffer} (selected : block.message.metadata.buffers[ordinal]? = some physical) :
    ∃ body buffer, logical[ordinal]? = some buffer ∧ buffer.plan.wire = physical ∧
      Arrow.BodyCompression.Lz4Frame.BufferWire
        (bodyLimits (streamLimits limits) (allowance.state descriptor)
          (workBeforeExpansion 0 (descriptor.metadataLength - 8) block.message)) body buffer ∧
      (body.slice physical.offset physical.length).toList =
        (input.toList.drop (descriptor.offset + descriptor.metadataLength + physical.offset)).take physical.length := by
  obtain ⟨body, buffer, found, plan, checked, bytes⟩ :=
    Arrow.Dictionary.Stream.Mixed.Values.Lz4.BodyWire.buffer_at wire selected
  have extent := block.metadataLength_atLeast source
  have offset : descriptor.offset + 8 + (descriptor.metadataLength - 8) =
      descriptor.offset + descriptor.metadataLength := by omega
  refine ⟨body, buffer, found, plan, checked, ?_⟩
  exact (show _ = (input.toList.drop
    (descriptor.offset + 8 + (descriptor.metadataLength - 8) + physical.offset)).take physical.length from
    bytes).trans (by rw [offset])

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4
