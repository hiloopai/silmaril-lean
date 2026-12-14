module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Open.Thms
import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.Thms
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Thms
import Silmaril.Semantics.Relational.Table.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Int32ByteArrayGroup (Limits)

variable {limits : Limits} (file : File limits)

theorem associated {g : Footer.RowGroup} (mem : g ∈ file.metadata.rowGroups)
    (i : Fin file.schema.width) {c : Footer.ColumnChunk} (at_ : g.columns[i.val]? = some c) :
    c.metadata.pathInSchema = [(file.schema.kind i).1] ∧
      c.metadata.physicalType = (file.schema.kind i).2.physical ∧ Footer.ColumnBounds file.footer.start c := by
  obtain ⟨_, _, paths, bounds⟩ := file.validated.groups g mem
  have pos : file.metadata.schema.tail[i.val]? = some (leaf (file.schema.kind i)) := by
    simp [file.leaves]
  have pair := congrArg (fun xs => xs[i.val]?) paths
  simp only [List.getElem?_map, at_, pos, Option.map_some, Option.some.injEq, Prod.mk.injEq] at pair
  obtain ⟨root, leaves, shape, _, _, _, _, _, _, typed⟩ := file.validated.schema
  rw [shape, List.tail_cons] at pos
  have physical := (typed _ (List.mem_of_getElem? pos)).1
  exact ⟨pair.1, pair.2.trans (Option.some.inj physical).symm, bounds _ (List.mem_of_getElem? at_)⟩

private theorem column {snapshot : Snapshot.Checked} {index : Nat} {g : Footer.RowGroup}
    {c : Footer.ColumnChunk} {span : Footer.Span} {frames : List Page.Frame} {field : String × Kind}
    (b : FlatColumn.Binding snapshot (Ordered.selection field)) {pages : List (List (Option (Value field.2)))}
    (atGroup : snapshot.groupAt index = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [field.1]) (physical : c.metadata.physicalType = field.2.physical)
    (rows : c.metadata.numValues = g.numRows) (codec : c.metadata.codec = 0)
    (extent : Page.columnSpan snapshot.footer.start c.metadata = some span)
    (framed : Page.HeaderWire.ChunkFrames limits.column.framing snapshot.bytes span frames)
    (witnesses : List.Forall₂ (fun f xs => PageSlots limits snapshot.bytes f field.2 xs) frames pages)
    (count : pages.flatten.length = g.numRows.toNat) :
    Ordered.ColumnWire limits index g field b pages.flatten := by
  obtain ⟨name, kind⟩ := field
  cases kind with
  | byteArray layout =>
    exact Int32ByteArrayGroup.V2Plain.ByteArray.columnWire b atGroup atColumn path physical rows codec
      extent framed witnesses count
  | int32 layout =>
    have calls : List.Forall₂ (FlatColumn.CallbackWire (Int32ByteArrayGroup.decodeInt32 limits layout) b.leaf
        c.metadata snapshot.bytes) frames pages := by
      apply List.Forall₂.imp _ witnesses
      rintro f slots ⟨w, fits⟩
      exact ⟨Int32ByteArrayGroup.V2Plain.decodeInt32_complete codec (codec.symm ▸ w) fits, w.length⟩
    refine ⟨c, span, frames, pages, atGroup, atColumn, by simpa [b.leafName, Ordered.selection] using path,
      physical, rows, codec, extent, Page.HeaderWire.readChunk_wire framed, ?_, calls, rfl, count⟩
    rw [← count]
    clear framed witnesses count
    induction calls with
    | nil => rfl
    | cons w _ ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.flatten_cons, List.length_append, ih]
      exact congrArg (· + _) w.2.symm

private def bindingAt {s : Snapshot.Checked} (metadata : s.metadata = file.metadata)
    (i : Fin file.schema.width) : FlatColumn.Binding s (Ordered.selection (file.schema.kind i)) :=
  ⟨i.val, leaf (file.schema.kind i), by rw [metadata, ← List.getElem?_tail]; simp [file.leaves], rfl, rfl, rfl⟩

theorem derivation : Nonempty (Ordered.Derivation limits file.bytes file.denote) := by
  obtain ⟨s, opened, bytes, footer, metadata⟩ :=
    Snapshot.check_flat_typed_wire (Failure := Unit) file.framed file.wire file.validated
  obtain ⟨size, lookup⟩ := Snapshot.check_groups opened
  rw [metadata] at size lookup
  obtain ⟨root, leaves, shape, _, _, _, arity, _⟩ := file.validated.schema
  have ls : leaves = List.ofFn (fun i => leaf (file.schema.kind i)) := by
    simpa only [shape, List.tail_cons] using file.leaves
  let binding := bindingAt file metadata
  refine ⟨⟨s, opened, root, leaves, by rw [metadata, shape], arity, ?_, binding, fun _ => rfl,
    file.groups, file.ordered.length_eq.symm.trans size.symm, ?_, rfl⟩⟩
  · simp [ls, File.denote]
  intro j hj
  have bound : j < file.metadata.rowGroups.length := file.ordered.length_eq.symm ▸ hj
  have atGroup : s.groupAt j = some file.metadata.rowGroups[j] := by
    rw [lookup, List.getElem?_eq_getElem bound]
  obtain ⟨rows, cols⟩ := file.ordered.get bound hj
  refine ⟨_, atGroup, rows, ?_⟩
  intro i
  obtain ⟨c, span, frames, pages, atColumn, values, codec, extent, framed, witnesses, slots⟩ := cols i
  obtain ⟨path, physical, _⟩ := associated file (List.getElem_mem bound) i atColumn
  have count : pages.flatten.length = file.metadata.rowGroups[j].numRows.toNat :=
    slots ▸ (file.groups[j].length_eq i).trans rows
  change Ordered.ColumnWire limits j _ (file.schema.kind i) (binding i) (file.groups[j].values i)
  erw [slots]
  exact column (binding i) atGroup atColumn path physical values codec
    (footer ▸ extent) (bytes ▸ framed) (bytes ▸ witnesses) count

private theorem read_column {snapshot : Snapshot.Checked} {index : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    {span : Footer.Span} {frames : List Page.Frame} {field : String × Kind}
    (b : FlatColumn.Binding snapshot (Ordered.selection field)) {pages : List (List (Option (Value field.2)))}
    (atGroup : snapshot.groupAt index = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [field.1]) (physical : c.metadata.physicalType = field.2.physical)
    (values : c.metadata.numValues = g.numRows) (codec : c.metadata.codec = 0)
    (extent : Page.columnSpan snapshot.footer.start c.metadata = some span)
    (fits : Int32ByteArrayGroup.V2Plain.ChunkFits limits.column g c)
    (wire : Page.HeaderWire.ChunkFrames limits.column.framing snapshot.bytes span frames)
    (crc : ∀ f ∈ frames, f.value.crc = none)
    (count : pages.flatten.length = g.numRows.toNat)
    (slots : List.Forall₂ (fun f xs => PageSlots limits snapshot.bytes f field.2 xs) frames pages) :
    Ordered.Bound.read limits index ⟨field, b⟩ = .ok pages.flatten := by
  have caps : ∀ f ∈ frames, f.value.crc = none ∧ f.value.compressedSize ≤ limits.column.maxPageBytes := by
    intro f mem
    refine ⟨crc f mem, ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem mem
    have w := slots.get hn (slots.length_eq ▸ hn)
    obtain ⟨_, kind⟩ := field
    cases kind
    · exact w.2.2.2.1
    · exact w.2.1.2.2.1
  obtain ⟨name, kind⟩ := field
  cases kind with
  | int32 layout =>
    have h := Int32ByteArrayGroup.V2Plain.readColumnFor_int32_frames b atGroup atColumn path physical values
      codec extent fits wire caps count (List.Forall₂.imp (fun _ _ w => w.1) slots)
    exact congrArg (Except.mapError (Ordered.Error.int32 index b.columnOrdinal)) h
  | byteArray layout =>
    have h := Int32ByteArrayGroup.V2Plain.ByteArray.readColumnFor_complete b atGroup atColumn path physical values
      codec extent fits wire caps count (List.Forall₂.imp (fun _ _ w => ⟨w.1, w.2.2⟩) slots)
    exact congrArg (Except.mapError (Ordered.Error.byteArray index b.columnOrdinal)) h

theorem read_columns :
    ∃ s, Snapshot.check (Failure := Unit) limits.snapshot file.bytes = .ok s ∧
      ∀ i : Fin file.schema.width, ∃ b : FlatColumn.Binding s (Ordered.selection (file.schema.kind i)),
        FlatColumn.bindColumn s (Ordered.selection (file.schema.kind i)) = .ok b ∧ b.columnOrdinal = i.val ∧
        ∀ j (hj : j < file.groups.length) g c, file.metadata.rowGroups[j]? = some g → g.columns[i.val]? = some c →
          Int32ByteArrayGroup.V2Plain.ChunkFits limits.column g c →
          (∀ frames, Page.HeaderWire.ChunkFrames limits.column.framing file.bytes
            (Int32ByteArrayGroup.V2Plain.dataSpan c.metadata) frames → ∀ f ∈ frames, f.value.crc = none) →
          Ordered.Bound.read limits j ⟨file.schema.kind i, b⟩ = .ok (file.groups[j].values i) := by
  obtain ⟨s, opened, bytes, footer, metadata⟩ :=
    Snapshot.check_flat_typed_wire (Failure := Unit) file.framed file.wire file.validated
  obtain ⟨root, leaves, shape, _, _, _, arity, _, names, typed⟩ := file.validated.schema
  have flat : FlatProjection.Events.FlatSchema s.metadata.schema := by
    refine ⟨root, leaves, by rw [metadata, shape], arity, names, ?_⟩
    intro l hl
    obtain ⟨t, rest⟩ := typed l hl
    exact ⟨by simp [t], rest⟩
  refine ⟨s, opened, ?_⟩
  intro i
  let b := bindingAt file metadata i
  refine ⟨b, FlatProjection.Events.bindColumn_complete flat b, rfl, ?_⟩
  intro j hj g c groupAt columnAt fits crc
  have atGroup : s.groupAt j = some g := by rw [(Snapshot.check_groups opened).2, metadata, groupAt]
  obtain ⟨hg, rfl⟩ := List.getElem?_eq_some_iff.mp groupAt
  obtain ⟨rows, cols⟩ := file.ordered.get hg hj
  obtain ⟨_, span, frames, pages, at_, values, codec, extent, wire, witnesses, order⟩ := cols i
  cases Option.some.inj (at_.symm.trans columnAt)
  obtain ⟨path, physical, bounds⟩ := associated file (List.getElem_mem hg) i columnAt
  have interval := bounds.2.2.1
  simp only [fits.dictionary, Option.getD_none, Footer.DataInterval] at interval
  have data : Page.columnSpan file.footer.start c.metadata = some (Int32ByteArrayGroup.V2Plain.dataSpan c.metadata) := by
    simp [Page.columnSpan, fits.dictionary, Footer.checkDataSpan, interval, Int32ByteArrayGroup.V2Plain.dataSpan]
  cases Option.some.inj (extent.symm.trans data)
  have count := (file.groups[j].length_eq i).trans rows
  erw [order] at count ⊢
  exact read_column b atGroup columnAt path physical values codec (footer ▸ extent)
    fits (bytes ▸ wire) (crc frames wire) count (bytes ▸ witnesses)

theorem project (i : Fin file.schema.width) :
    file.denote.rows.map (· i) = (file.groups.map fun g => g.values i).flatten := by
  change ((file.groups.map AlignedColumns.toRows).flatten.map (· i)) = _
  rw [List.map_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  exact congrArg (fun cs : Scan.Columns file.schema Value => cs.values i) (AlignedColumns.ofRows_toRows g)

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain
