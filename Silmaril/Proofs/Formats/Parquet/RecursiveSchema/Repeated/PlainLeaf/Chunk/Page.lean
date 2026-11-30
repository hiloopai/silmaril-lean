module

public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.ListPath.Chunk.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Chunk.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Chunk.Thms
import Silmaril.Formats.Parquet.Page.Checksum.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk

open Silmaril.Formats Parquet
open Parquet.RecursiveSchema.Repeated.PlainLeaf
open Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk
open Parquet.RecursiveSchema.ListPath.Chunk (Sections State scan_wire)

variable {α : Type} {decode : ValueDecoder α}

private theorem bind_ok {α β ε : Type} {first : Except ε α} {next : α → Except ε β} {out : β}
    (read : (first >>= next) = .ok out) : ∃ found, first = .ok found ∧ next found = .ok out := by
  cases first with
  | error => contradiction
  | ok result => exact ⟨result, rfl, read⟩

private theorem from_mapError {α ε δ : Type} {first : Except ε α} {wrap : ε → δ} {out : α}
    (read : first.mapError wrap = .ok out) : first = .ok out := by
  cases first with
  | error => simp [Except.mapError] at read
  | ok => simpa only [Except.mapError, Except.ok.injEq] using read

private theorem decoded_slots {plan : Plan} {sections : Sections} {start : State} {ceiling : Nat}
    {reps defs : List Nat} {suffix : Bytes} {decoded : Decoded α}
    (read : decodeSlots decode plan sections start ceiling reps defs suffix = .ok decoded) :
    SlotsWire decode plan suffix start ceiling sections reps defs decoded := by
  unfold decodeSlots at read
  obtain ⟨_, scanned, read⟩ := bind_ok read
  obtain ⟨_, values, read⟩ := bind_ok read
  obtain ⟨_, aligned, done⟩ := bind_ok read
  cases Except.ok.inj done
  obtain ⟨present, retained⟩ := FlatPage.reconstruct_ok_iff.mp (from_mapError aligned)
  exact ⟨rfl, rfl, rfl, scan_wire (from_mapError scanned), present, retained.symm ▸ from_mapError values⟩

private theorem original_body {limits : Limits} {source body : Bytes} {frame : Page.Frame}
    (read : RecursiveSchema.Repeated.Chunk.readV1Body limits.payload .uncompressed source frame = .ok body) :
    source.slice? frame.payload.start (some frame.payload.stop) = some body := by
  obtain ⟨status, checked, done⟩ := bind_ok read
  cases Except.ok.inj done
  apply (Page.Checksum.payload_exact (frame := frame) (source := source) ?_).1
  cases status with
  | absent => exact (Page.Checksum.verify_absent_iff.mp (from_mapError checked)).2.1
  | valid => exact (Page.Checksum.verify_valid_iff.mp (from_mapError checked)).2.1

public theorem decode_v1_wire {limits : Limits} {plan : Plan} {source : Bytes} {frame : Page.Frame}
    {start : State} {remaining ceiling : Nat} {decoded : Decoded α}
    (read : decodeV1 decode limits plan source frame start remaining ceiling = .ok decoded) :
    V1Wire decode limits plan source frame start remaining ceiling decoded := by
  unfold decodeV1 at read
  obtain ⟨info, header, read⟩ := bind_ok read
  obtain ⟨body, payload, read⟩ := bind_ok read
  obtain ⟨reps, repRead, read⟩ := bind_ok read
  obtain ⟨defs, defRead, read⟩ := bind_ok read
  obtain ⟨kind, ⟨encoding, definitions, repetitions⟩, cap, sizes⟩ :=
    RecursiveSchema.Chunk.admitPageWith_wire (from_mapError header)
  have bodyRead := from_mapError payload
  have bodyWire := RecursiveSchema.Repeated.Chunk.readV1Body_wire (fun _ => sizes rfl) bodyRead
  obtain ⟨repWire, repCount⟩ := RecursiveSchema.Repeated.Chunk.readLevels_wire (from_mapError repRead)
  obtain ⟨defWire, defCount⟩ := RecursiveSchema.Repeated.Chunk.readLevels_wire (from_mapError defRead)
  have spans := RecursiveSchema.ListPath.Chunk.sections_wire
    (plan := plan) (input := stored source frame) (original_body bodyRead) repWire defWire
  have slots := decoded_slots read
  refine ⟨info, body, reps, defs, kind, encoding, definitions, repetitions, cap, bodyWire, ?_,
    repCount, defCount, ?_⟩
  · rw [slots.sectionsExact]
    exact spans
  · rw [slots.sectionsExact]
    exact slots

public theorem decode_v2_wire {limits : Limits} {plan : Plan} {source : Bytes} {frame : Page.Frame}
    {start : State} {remaining ceiling : Nat} {decoded : Decoded α}
    (read : decodeV2 decode limits plan source frame start remaining ceiling = .ok decoded) :
    V2Wire decode limits plan source frame start remaining ceiling decoded := by
  unfold decodeV2 at read
  obtain ⟨info, header, read⟩ := bind_ok read
  obtain ⟨parts, levels, read⟩ := bind_ok read
  obtain ⟨_, suffix, read⟩ := bind_ok read
  obtain ⟨checked, counts, done⟩ := bind_ok read
  cases Except.ok.inj done
  obtain ⟨kind, encoding, cap, sizes⟩ := RecursiveSchema.Repeated.Chunk.admitV2Page_wire (from_mapError header)
  obtain ⟨_, bounded, wire⟩ := RecursiveSchema.Repeated.Chunk.readV2SuffixWith_wire (from_mapError suffix)
  have uncompressed : RecursiveSchema.Repeated.Chunk.ColumnCodec.uncompressed.v2 info = 0 := by
    cases info with
    | mk _ _ _ _ _ _ flag => cases flag <;> rfl
  cases wire with
  | raw _ length =>
    change _ = frame.value.uncompressedSize - RecursiveSchema.Repeated.Chunk.v2LevelBytes info at length
    obtain ⟨first, rows, nulls, slots⟩ := RecursiveSchema.Repeated.Chunk.checkV2Counts_wire counts
    exact ⟨info, parts, checked, kind, encoding, cap, sizes uncompressed,
      RecursiveSchema.Repeated.Chunk.readV2SectionsWith_wire (from_mapError levels),
      by omega, first, rows, nulls, decoded_slots slots, rfl⟩
  | compressed _ nonzero _ _ _ _ _ => exact (nonzero uncompressed).elim

public theorem decode_page_wire {limits : Limits} {plan : Plan} {source : Bytes} {frame : Page.Frame}
    {start : State} {remaining ceiling : Nat} {decoded : Decoded α}
    (read : decodePage decode limits plan source frame start remaining ceiling = .ok decoded) :
    DataWire decode limits plan source frame start remaining ceiling decoded := by
  unfold decodePage at read
  split at read
  · exact .v2 (decode_v2_wire read)
  · exact .v1 (decode_v1_wire read)

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk
