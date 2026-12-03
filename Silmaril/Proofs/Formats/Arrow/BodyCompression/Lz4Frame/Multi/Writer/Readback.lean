module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.Defs
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Thms
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Write.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer

open Silmaril.Formats
open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer

theorem emitBody_readback {limits : Multi.Limits} {sources : List ByteArray} {body : EncodedBody}
    (written : emitBody limits sources = .ok body) : Readback limits 0 sources body := by
  unfold emitBody at written
  cases checked : Internal.emitChecked limits 0 sources with
  | error => simp [checked, Except.map] at written
  | ok result =>
    simp [checked, Except.map] at written
    exact written ▸ result.readback

private theorem padding_bytes (offset : Nat) (pieces : List KBytes) :
    (Arrow.Writer.packBuffers offset pieces).2.toList =
      pieces.flatMap (fun piece => piece.toList ++ List.replicate (Arrow.Writer.padding piece.len) 0) := by
  induction pieces generalizing offset with
  | nil => rfl
  | cons piece tail ih =>
    simp only [Arrow.Writer.packBuffers, KBytes.toList_append, KBytes.toList_zeros,
      List.flatMap_cons, List.append_assoc, ih]

theorem packed_wire {limits : Multi.Limits} {reserved : Nat} {sources : List ByteArray}
    {body : EncodedBody} (checked : Readback limits reserved sources body) :
    ∃ pieces : List KBytes,
      Arrow.Writer.PackedWire body.bytes.toList 0 pieces body.descriptors ∧
      body.bytes.toList =
        pieces.flatMap (fun piece => piece.toList ++ List.replicate (Arrow.Writer.padding piece.len) 0) := by
  obtain ⟨raw, descriptors, bytes⟩ := checked.packed
  let pieces := raw.map BodyCompression.Internal.pack
  have wf : ∀ piece ∈ pieces, piece.wf = true := by
    intro piece member
    obtain ⟨source, _, rfl⟩ := List.mem_map.mp member
    exact (BodyCompression.Internal.pack_sound source).1
  refine ⟨pieces, ?_, ?_⟩
  · rw [bytes, (BodyCompression.Internal.pack_sound _).2, descriptors]
    exact Arrow.Writer.packBuffers_exact pieces wf
  · rw [bytes, (BodyCompression.Internal.pack_sound _).2]
    exact padding_bytes 0 pieces

theorem decoded_wire {limits : Multi.Limits} {reserved : Nat} {sources : List ByteArray}
    {body : EncodedBody} (checked : Readback limits reserved sources body) :
    ∃ buffers,
      Multi.readBody limits body.bytes.len body.bytes body.descriptors = .ok buffers ∧
      Multi.BodyWire limits body.bytes.len body.bytes body.descriptors buffers ∧
      buffers.map (·.bytes.toList) = sources.map (fun source => source.data.toList) := by
  obtain ⟨_, buffers, _, read, _, exact⟩ := checked.decoded
  exact ⟨buffers, read, Multi.readBody_sound read, exact⟩

theorem emitRecord_readback {limits : Multi.Limits} {observation : ObservationLimits}
    {input : Arrow.Writer.BatchInput} {record : Record}
    (written : emitRecord limits observation input = .ok record) :
    RecordReadback limits observation input record := by
  unfold emitRecord at written
  cases checked : Internal.emitRecordChecked limits observation input with
  | error => simp [checked, Except.map] at written
  | ok result =>
    simp [checked, Except.map] at written
    exact written ▸ result.property

end Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer
