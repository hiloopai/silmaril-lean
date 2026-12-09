module

public import Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Defs
import Silmaril.Formats.Parquet.FlatColumn.Thms
import Silmaril.Formats.Parquet.OffsetIndex.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Window.Selective

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn
open Silmaril.Formats.Parquet.FlatColumn.Window.Selective
open Silmaril.Formats.Arrow.RowSlice (Window)

variable {snapshot : Snapshot.Checked} {selection : Selection} {α ε : Type}
variable {binding : Binding snapshot selection} {limits : FlatColumn.Limits} {policy : Policy}
variable {decode : DecodePage α ε} {group : Nat}

theorem source_frames (prepared : Prepared binding limits policy decode group) :
    ∃ original column chunk frames,
      snapshot.groupAt group = some original ∧
      original.columns[binding.columnOrdinal]? = some column ∧
      Page.columnSpan snapshot.footer.start column.metadata = some chunk ∧
      Page.readChunk limits.framing snapshot.bytes chunk = .ok frames ∧
      prepared.pages.map OffsetIndex.Entry.frame = frames ∧
      prepared.rowCount = original.numRows.toNat ∧
      OffsetIndex.Partition 0 prepared.rowCount prepared.pages := by
  obtain ⟨original, chunk, frames, _, _, selected, found, ranged, framed, rows, matched⟩ := prepared.admitted
  obtain ⟨_, ordered, partition⟩ := OffsetIndex.matchPages_sound matched
  exact ⟨original, prepared.column, chunk, frames, selected, found, ranged, framed, ordered, rows, partition⟩

private theorem prepared_wire (prepared : Prepared binding limits policy decode group) :
    ∃ slots pages,
      readColumn binding limits policy decode group = .ok slots ∧
      OffsetIndex.Partition 0 prepared.rowCount prepared.pages ∧
      List.Forall₂ (CallbackWire decode binding.leaf prepared.column.metadata snapshot.bytes)
        (prepared.pages.map OffsetIndex.Entry.frame) pages ∧
      slots = pages.flatten := by
  obtain ⟨original, chunk, frames, slots, full, selected, found, ranged, framed, _, matched⟩ :=
    prepared.admitted
  obtain ⟨wireGroup, wireColumn, wireChunk, wireFrames, pages, groupAt, columnAt, _, _, _, _,
    wireRange, wireFramed, _, decoded, flattened, _⟩ := readColumn_wire full
  have sameGroup := Option.some.inj (selected.symm.trans groupAt)
  subst wireGroup
  have sameColumn := Option.some.inj (found.symm.trans columnAt)
  subst wireColumn
  have sameChunk := Option.some.inj (ranged.symm.trans wireRange)
  subst wireChunk
  have sameFrames := Except.ok.inj (framed.symm.trans wireFramed)
  subst wireFrames
  obtain ⟨_, framesEq, partition⟩ := OffsetIndex.matchPages_sound matched
  exact ⟨slots, pages, full, partition, framesEq ▸ decoded, flattened⟩

private theorem select_append (window : Window) (first rest : List α) :
    window.select (first ++ rest) =
      window.select first ++ (window.after first.length).select rest := by
  simp only [Window.select, Window.after, List.drop_append, List.take_append, List.length_drop]

private theorem select_length (window : Window) (slots : List α) :
    (window.select slots).length = window.keptCount slots.length := by
  simp [Window.select, Window.keptCount]

private theorem flatRows_slots {header : Page.Header} {count : Nat}
    (rows : OffsetIndex.FlatRows header.kind count) : pageSlots header = count := by
  unfold pageSlots
  generalize header.kind = kind at rows ⊢
  cases rows with
  | v1 => rfl
  | v2 _ counts _ => exact counts

private theorem readPieces_exact (prepared : Prepared binding limits policy decode group)
    {start stop : Nat} {entries : List OffsetIndex.Entry} {pages : List (List (Option α))}
    (partition : OffsetIndex.Partition start stop entries)
    (decoded : List.Forall₂ (CallbackWire decode binding.leaf prepared.column.metadata snapshot.bytes)
      (entries.map OffsetIndex.Entry.frame) pages) (window : Window) (ordinal : Nat) :
    prepared.readPieces (pieces window ordinal entries) =
      .ok ⟨window.select pages.flatten, (pieces window ordinal entries).map Piece.ordinal⟩ := by
  induction partition generalizing pages window ordinal with
  | nil =>
    cases decoded
    simp [pieces, Prepared.readPieces, Window.select, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | @cons _ _ entry rest _ _ rows _ _ _ ih =>
    change List.Forall₂ _ (entry.frame :: rest.map OffsetIndex.Entry.frame) pages at decoded
    cases decoded with
    | @cons _ slots _ pages wire tail =>
      have pageCount : pageSlots entry.frame.value = entry.rowCount := flatRows_slots rows
      obtain ⟨read, length⟩ := wire
      rw [pageCount] at length
      have next := ih tail (window.after entry.rowCount) (ordinal + 1)
      simp only [List.flatten_cons, select_append, length]
      by_cases empty : window.keptCount entry.rowCount = 0
      · have dropped : window.select slots = [] :=
          List.length_eq_zero_iff.mp ((select_length window slots).trans (length ▸ empty))
        simp only [pieces, empty, ite_eq_left, dropped, List.nil_append]
        exact next
      · have step : prepared.readPiece ⟨entry, ordinal, window⟩ =
            .ok ⟨window.select slots, [ordinal]⟩ := by
          simp [Prepared.readPiece, read, Except.mapError, Except.map]
        rw [pieces, ite_eq_right empty, List.map_cons]
        unfold Prepared.readPieces at next ⊢
        rw [List.mapM_cons, step]
        cases later : List.mapM prepared.readPiece (pieces (window.after entry.rowCount) (ordinal + 1) rest) with
        | error cause => simp [later, Bind.bind, Except.bind] at next
        | ok parts =>
          simp only [later, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at next
          simpa [Bind.bind, Except.bind, Pure.pure, Except.pure] using Result.mk.inj next

theorem read_exact (prepared : Prepared binding limits policy decode group)
    {budget : FlatColumn.Window.Selective.Limits} {windows : List Window} {output : List (Result α)}
    (read : prepared.read budget windows = .ok output) :
    ∃ slots, readColumn binding limits policy decode group = .ok slots ∧
      output = windows.map (fun window =>
        ⟨window.select slots, (pieces window 0 prepared.pages).map Piece.ordinal⟩) := by
  obtain ⟨slots, pages, full, partition, decoded, flat⟩ := prepared_wire prepared
  refine ⟨slots, full, ?_⟩
  have exactReads : (windows.map fun window => pieces window 0 prepared.pages).mapM prepared.readPieces =
      .ok (windows.map fun window => (⟨window.select slots,
        (pieces window 0 prepared.pages).map Piece.ordinal⟩ : Result α)) := by
    rw [List.mapM_map, flat]
    simp only [Function.comp_def, readPieces_exact prepared partition decoded]
    exact List.mapM_pure (m := Except (FlatColumn.Window.Selective.Error ε))
  unfold Prepared.read at read
  simp only [Bind.bind, Except.bind] at read
  split at read
  next => simp at read
  next =>
    split at read
    next => simp at read
    next =>
      split at read
      next => simp at read
      next =>
        split at read
        next => simp at read
        next =>
          rw [exactReads] at read
          exact (Except.ok.inj read).symm

theorem prepare_sourceError {cause : FlatColumn.Error ε} (failed : readColumn binding limits policy decode group = .error cause) :
    prepare binding limits policy decode group = .error (.source cause) := by
  unfold prepare
  split
  next actual observed => rw [failed] at observed; cases observed; rfl
  next original observed => rw [failed] at observed; contradiction

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Window.Selective
