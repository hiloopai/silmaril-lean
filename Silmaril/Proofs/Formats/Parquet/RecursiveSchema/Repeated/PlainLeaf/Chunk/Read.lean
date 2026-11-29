module

public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Defs
import Silmaril.Formats.Parquet.Page.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Page

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk

open Silmaril.Formats Parquet
open Parquet.RecursiveSchema.Repeated.PlainLeaf
open Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk
open Parquet.RecursiveSchema.ListPath.Chunk (State)

variable {α : Type} {decode : ValueDecoder α} {physicalType : Footer.PhysicalType}
variable {snapshot : Snapshot.Checked} {plan : Plan} {column group : Nat}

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

private theorem frames_wire {limits : Limits} {carrier : CarrierFor physicalType snapshot plan group column} {frames : List Page.Frame}
    {ordinal : Nat} {start : State} {reverse : List (ObservedPage α)} {output : Observation α}
    (read : decodeFrames decode limits carrier frames ordinal start reverse = .ok output) :
    ∃ pages, output.pages = reverse.reverse ++ pages ∧ pages.map ObservedPage.frame = frames ∧
      Chain decode limits carrier start output.stop frames pages := by
  induction frames generalizing ordinal start reverse output with
  | nil =>
    cases Except.ok.inj read
    exact ⟨[], by simp, rfl, .nil _⟩
  | cons frame frames ih =>
    obtain ⟨decoded, checked, tail⟩ := bind_ok read
    obtain ⟨pages, ordered, originals, chain⟩ := ih tail
    exact ⟨⟨frame, start, decoded⟩ :: pages, by simpa [List.reverse_cons, List.append_assoc] using ordered,
      by simp [originals], .cons (decode_page_wire (from_mapError checked)) chain⟩

private theorem total_counts {carrier : CarrierFor physicalType snapshot plan group column} {frames : List Page.Frame}
    {observed output : Observation α} (read : checkTotals carrier frames observed = .ok output) :
    output = observed ∧ observed.stop.slots = carrier.chunk.metadata.numValues.toNat ∧
      observed.stop.rows = carrier.rowGroup.numRows.toNat ∧
      carrier.chunk.metadata.totalCompressedSize = Int.ofNat (RecursiveSchema.Repeated.Chunk.storedChunkBytes frames) ∧
      carrier.chunk.metadata.totalUncompressedSize = Int.ofNat (RecursiveSchema.Repeated.Chunk.rawChunkBytes frames) := by
  unfold checkTotals at read
  dsimp only at read
  split at read
  · contradiction
  rename_i slots
  split at read
  · contradiction
  rename_i rows
  split at read
  · contradiction
  rename_i stored
  split at read
  · contradiction
  rename_i raw
  exact ⟨(Except.ok.inj read).symm, Decidable.not_not.mp slots, Decidable.not_not.mp rows,
    Decidable.not_not.mp stored, Decidable.not_not.mp raw⟩

public theorem read_wire {limits : Limits} {carrier : CarrierFor physicalType snapshot plan group column} {output : Observation α}
    (accepted : Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.read decode limits carrier = .ok output) : Wire decode limits carrier output := by
  unfold Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.read at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  rename_i bytes
  split at accepted
  · contradiction
  rename_i slots
  split at accepted
  · contradiction
  rename_i rows
  obtain ⟨frames, framed, accepted⟩ := bind_ok accepted
  obtain ⟨observed, decoded, accepted⟩ := bind_ok accepted
  obtain ⟨same, slotCount, rowCount, stored, raw⟩ := total_counts accepted
  subst output
  obtain ⟨pages, ordered, exactFrames, chain⟩ := frames_wire decoded
  simp only [List.reverse_nil, List.nil_append] at ordered
  have original : observed.frames = frames := by rw [Observation.frames, ordered, exactFrames]
  have parsed : Page.readChunk limits.framing snapshot.bytes carrier.span = .ok observed.frames :=
    original ▸ from_mapError framed
  exact ⟨parsed, (Page.readChunk_chain parsed).2.2, original ▸ ordered ▸ chain,
    slotCount, rowCount, original ▸ stored, original ▸ raw,
    Nat.le_of_not_gt bytes, Nat.le_of_not_gt slots, Nat.le_of_not_gt rows⟩

public theorem chain_page {limits : Limits} {carrier : CarrierFor physicalType snapshot plan group column}
    {start stop : State} {frames : List Page.Frame} {pages : List (ObservedPage α)}
    (chain : Chain decode limits carrier start stop frames pages)
    {page : ObservedPage α} (member : page ∈ pages) :
    DataWire decode limits plan snapshot.bytes page.frame page.start
      (carrier.chunk.metadata.numValues.toNat - page.start.slots) carrier.rowGroup.numRows.toNat page.decoded := by
  induction chain with
  | nil => simp at member
  | cons current _ tail =>
    rcases List.mem_cons.mp member with rfl | later
    · exact current
    · exact tail later

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk
