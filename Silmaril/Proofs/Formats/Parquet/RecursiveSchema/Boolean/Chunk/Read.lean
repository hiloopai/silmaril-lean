module

public import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Defs
import Silmaril.Formats.Parquet.Page.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Page

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Boolean.Chunk

open Silmaril.Formats Parquet
open Parquet.RecursiveSchema.Boolean
open Parquet.RecursiveSchema.Boolean.Chunk
open Parquet.RecursiveSchema.ListPath.Chunk (State)

variable {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked} {column group : Nat}
variable {binding : Binding schemaLimits snapshot column}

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

private theorem frames_wire {limits : Limits} {carrier : Carrier binding group} {frames : List Page.Frame}
    {ordinal : Nat} {start : State} {reverse : List ObservedPage} {output : Observation}
    (read : decodeFrames limits carrier frames ordinal start reverse = .ok output) :
    ∃ pages, output.pages = reverse.reverse ++ pages ∧ pages.map ObservedPage.frame = frames ∧
      Chain limits carrier start output.stop frames pages := by
  induction frames generalizing ordinal start reverse output with
  | nil =>
    cases Except.ok.inj read
    exact ⟨[], by simp, rfl, .nil _⟩
  | cons frame frames ih =>
    obtain ⟨decoded, checked, tail⟩ := bind_ok read
    obtain ⟨pages, ordered, originals, chain⟩ := ih tail
    exact ⟨⟨frame, start, decoded⟩ :: pages, by simpa [List.reverse_cons, List.append_assoc] using ordered,
      by simp [originals], .cons (decode_page_wire (from_mapError checked)) chain⟩

private theorem total_counts {carrier : Carrier binding group} {frames : List Page.Frame}
    {observed output : Observation} (read : checkTotals carrier frames observed = .ok output) :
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

public theorem read_wire {limits : Limits} {carrier : Carrier binding group} {output : Observation}
    (accepted : Parquet.RecursiveSchema.Boolean.Chunk.read limits carrier = .ok output) : Wire limits carrier output := by
  unfold Parquet.RecursiveSchema.Boolean.Chunk.read at accepted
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

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Boolean.Chunk
