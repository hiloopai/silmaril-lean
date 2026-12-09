module

public import Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer.Defs
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Prelude.Bytes.Digits.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.Zstd.Writer

open Silmaril.Formats
open Silmaril.Formats.Arrow (Buffer)
open Silmaril.Formats.Arrow.BodyCompression (ExpandedBuffer Encoding)
open Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer
open Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer.Internal

private theorem frame_size (size : Nat) (rle : Bool) (bytes : List UInt8) :
    (frameBytes size rle bytes).length = 12 + bytes.length := by
  simp [frameBytes, Compression.Zstd.magic, KBytes.length_unpack] <;> omega

private theorem pack_length (bytes : List UInt8) :
    (Arrow.BodyCompression.Internal.pack bytes).len = bytes.length := by
  obtain ⟨wf, exact⟩ := Arrow.BodyCompression.Internal.pack_sound bytes
  rw [← KBytes.length_toList _ wf, exact]

theorem piece_size (input : Input)
    (source : match input with | .literal bytes | .raw bytes => bytes.wf = true | _ => True) :
    (piece input).len = wireSize input := by
  unfold piece
  rw [pack_length]
  cases input with
  | empty => rfl
  | literal bytes => simp [wireSize, KBytes.length_unpack, KBytes.length_toList _ source]
  | raw bytes => simp [wireSize, frameSize, KBytes.length_unpack, frame_size, KBytes.length_toList _ source]
  | run byte count => simp [wireSize, frameSize, KBytes.length_unpack, frame_size]

theorem emit_sound {limits : Limits} {inputs : List Input} {body : Body}
    (success : emit limits inputs = .ok body) : Readback limits inputs body := by
  unfold emit at success
  cases emitted : emitChecked limits inputs with
  | error cause => simp [emitted, Except.map] at success
  | ok result =>
    simp only [emitted, Except.map, Except.ok.injEq] at success
    exact success ▸ result.property

theorem packed {limits : Limits} {inputs : List Input} {body : Body}
    (success : Readback limits inputs body) :
    Arrow.Writer.PackedWire body.bytes.toList 0 (inputs.map piece) body.descriptors := by
  rw [success.canonical]
  have sources : ∀ encoded ∈ inputs.map piece, encoded.wf = true := by
    intro encoded member
    obtain ⟨input, _, rfl⟩ := List.mem_map.mp member
    exact (Arrow.BodyCompression.Internal.pack_sound _).1
  unfold assemble
  dsimp only
  rw [(Arrow.BodyCompression.Internal.pack_sound _).2]
  exact Arrow.Writer.packBuffers_exact _ sources

theorem buffer_at {limits : Limits} {inputs : List Input} {body : Body} (success : Readback limits inputs body)
    {ordinal : Nat} {input : Input} (selected : inputs[ordinal]? = some input) :
    ∃ (descriptor : Buffer) (buffers : List ExpandedBuffer) (expanded : ExpandedBuffer),
      body.descriptors[ordinal]? = some descriptor ∧
      Arrow.BodyCompression.readBuffers limits.body body.bytes.len body.bytes body.descriptors =
        .ok buffers ∧ buffers[ordinal]? = some expanded ∧ expanded.plan.wire = descriptor ∧
      descriptor.length = (piece input).len ∧
      (body.bytes.slice descriptor.offset descriptor.length).toList = (piece input).toList ∧
      expanded.plan.encoding = input.encoding ∧ expanded.bytes.toList = input.logicalBytes ∧
      Arrow.BodyCompression.BufferWire limits.body body.bytes expanded := by
  have pieceAt : (inputs.map piece)[ordinal]? = some (piece input) := by
    simp [List.getElem?_map, selected]
  obtain ⟨descriptor, atDescriptor, length, bytes⟩ := (packed success).piece_at pieceAt
  obtain ⟨buffers, accepted, same⟩ := success.expanded
  obtain ⟨expanded, atOutput, fromDescriptor, wire, physical⟩ :=
    (Arrow.BodyCompression.readBuffers_sound accepted).buffer_at atDescriptor
  have exact := congrArg (fun (observed : List (Encoding × List UInt8)) =>
    observed[ordinal]?) same
  simp only [List.getElem?_map, atOutput, selected, Option.map_some, Option.some.injEq, Prod.mk.injEq] at exact
  exact ⟨descriptor, buffers, expanded, atDescriptor, accepted, atOutput, fromDescriptor,
    length, physical.trans bytes, exact.1, exact.2, wire⟩

end Silmaril.Proofs.Formats.Arrow.BodyCompression.Zstd.Writer
