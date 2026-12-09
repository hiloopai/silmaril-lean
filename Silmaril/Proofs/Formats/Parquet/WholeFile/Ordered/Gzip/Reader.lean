module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip.Reader.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Thms
import Silmaril.Formats.Parquet.FlatColumn.Thms
import Mathlib.Data.List.Forall2
import Silmaril.Formats.Parquet.PageBody.Thms
import Batteries.Data.List.Lemmas

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Gzip

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip

theorem gzip_specified {codecId : Int} (same : codecId = Payload.Codec.gzip.id) :
    ∀ codec, Payload.Codec.ofId codecId = some codec → PageBody.Specified codec := by
  intro codec found
  subst same
  cases Option.some.inj found
  trivial

theorem plain_holds {ε : Type} {kind : ScalarPage.Kind} {limits : ScalarPage.Limits}
    {layout : FlatColumn.Layout} {lift : FlatColumn.Plain.PageError → ε}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {header : Page.Header}
    {body : Silmaril.Formats.Bytes} {slots : List (Option kind.Value)}
    (decoded : (FlatColumn.Plain.decodePage kind limits layout leaf metadata header body).mapError lift =
      .ok slots)
    (isGzip : metadata.codec = Payload.Codec.gzip.id) :
    ∃ params expanded, FlatColumn.pageParameters layout metadata.codec header = some params ∧
      PageBody.Holds metadata.codec params.sizes params.version body.toList expanded ∧
      PageBody.Fits limits params.sizes := by
  cases plain : FlatColumn.Plain.decodePage kind limits layout leaf metadata header body with
  | error _ => simp [plain, Except.mapError] at decoded
  | ok out =>
    exact PageBody.plain_decodePage_holds plain (gzip_specified isGzip)

/-- Add the GZIP page-body evidence to checked column evidence. -/
theorem enrich {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection} {α ε : Type}
    {codec : ChunkCodec} {binding : FlatColumn.Binding snapshot selection} {limits : Ordered.Gzip.Limits}
    {decode : FlatColumn.DecodePage α ε} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option α)}
    (wire : FlatColumn.ColumnWireWith codec.profile binding limits.base.base.column
      (FlatColumn.CheckedCallbackWire codec.profile limits.base.base.column decode binding.leaf) index group slots)
    (holds : codec = .gzip → ∀ leaf metadata header body out,
      metadata.codec = Payload.Codec.gzip.id → decode leaf metadata header body = .ok out →
      ∃ params expanded, FlatColumn.pageParameters selection.layout metadata.codec header = some params ∧
        PageBody.Holds metadata.codec params.sizes params.version body.toList expanded ∧
        PageBody.Fits limits.scalar params.sizes) :
    CodecWire codec binding limits decode index group slots := by
  obtain ⟨column, chunk, frames, pages, found, located, path, physical, count, codecEq, span, framed,
    declared, paged, flattened, length⟩ := wire
  refine ⟨column, chunk, frames, pages, found, located, path, physical, count, codecEq, span, framed,
    declared, paged.imp fun frame page checked => ⟨checked, ?_⟩, flattened, length⟩
  cases codec with
  | base _ => trivial
  | gzip => exact holds rfl _ _ _ _ _ codecEq checked.2.1

theorem readBound_wire {snapshot : Snapshot.Checked} {limits : Ordered.Gzip.Limits} {index : Nat}
    {bound : Ordered.Bound snapshot} {slots : List (Option (Value bound.column.2))}
    (read : readBound limits index bound = .ok slots) :
    ∃ group, ColumnWire limits index group bound.column bound.binding slots := by
  obtain ⟨⟨name, kind⟩, binding⟩ := bound
  cases kind with
  | int32 layout =>
    unfold readBound at read
    cases codec : chunkCodec snapshot index binding.columnOrdinal with
    | error _ => simp [codec, bind, Except.bind] at read
    | ok codec' =>
      cases column : FlatColumn.readColumnFor codec'.profile binding limits.base.base.column
          Plain.ByteArray.File.policy (decodeInt32 limits layout codec') index with
      | error _ => simp [codec, column, bind, Except.bind, Except.mapError] at read
      | ok values =>
        simp only [codec, column, bind, Except.bind, Except.mapError] at read
        have same : values = slots := Except.ok.inj read
        subst same
        obtain ⟨group, wire⟩ := FlatColumn.readColumnFor_checked_wire column
        exact ⟨group, codec', enrich wire (by
          intro same leaf metadata header body out isGzip decoded
          subst same
          exact plain_holds (kind := .int32) (lift := Int32Error.gzip) decoded isGzip)⟩
  | byteArray layout =>
    unfold readBound at read
    cases codec : chunkCodec snapshot index binding.columnOrdinal with
    | error _ => simp [codec, bind, Except.bind] at read
    | ok codec' =>
      cases column : FlatColumn.readColumnFor codec'.profile binding limits.base.base.column
          Plain.ByteArray.File.policy (decodeByteArray limits layout codec') index with
      | error _ => simp [codec, column, bind, Except.bind, Except.mapError] at read
      | ok values =>
        simp only [codec, column, bind, Except.bind, Except.mapError] at read
        have same : values = slots := Except.ok.inj read
        subst same
        obtain ⟨group, wire⟩ := FlatColumn.readColumnFor_checked_wire column
        exact ⟨group, codec', enrich wire (by
          intro same leaf metadata header body out isGzip decoded
          subst same
          exact plain_holds (kind := .byteArray limits.base.values) (lift := ByteArrayError.gzip) decoded isGzip)⟩

theorem ColumnWire_groupAt {snapshot : Snapshot.Checked} {limits : Ordered.Gzip.Limits}
    {index : Nat} {group : Footer.RowGroup} {column : String × Kind}
    {binding : FlatColumn.Binding snapshot (Ordered.selection column)}
    {slots : List (Option (Value column.2))}
    (wire : ColumnWire limits index group column binding slots) :
    snapshot.groupAt index = some group := by
  obtain ⟨name, kind⟩ := column
  cases kind with
  | int32 =>
    obtain ⟨_, _, _, _, _, located, _⟩ := wire
    exact located
  | byteArray =>
    obtain ⟨_, _, _, _, _, located, _⟩ := wire
    exact located

theorem readGroup_wire {checked : Ordered.Checked} {limits : Ordered.Gzip.Limits} {index : Nat}
    {columns : Scan.Columns checked.schema Value}
    (read : readGroup checked limits index = .ok columns) :
    ∃ group, checked.snapshot.groupAt index = some group ∧
      columns.rowCount = group.numRows.toNat ∧
      ∀ i, ColumnWire limits index group (checked.schema.kind i) (checked.binding i)
        (columns.values i) := by
  unfold readGroup at read
  cases found : checked.snapshot.groupAt index with
  | none => simp [found, throw, throwThe, MonadExceptOf.throw] at read
  | some group =>
    simp only [found, bind, Except.bind] at read
    cases sequenced : Ordered.sequenceFin
        (β := fun i => List (Option (Value (checked.schema.kind i).2)))
        (fun i => readBound limits index (checked.bound.get i)) with
    | error _ => simp [sequenced] at read
    | ok values =>
      simp only [sequenced] at read
      split at read
      · simp only [pure, Except.pure, Except.ok.injEq] at read
        subst read
        refine ⟨group, rfl, rfl, fun i => ?_⟩
        obtain ⟨group', wire⟩ := readBound_wire (Ordered.sequenceFin_ok sequenced i)
        have same : group' = group :=
          Option.some.inj ((ColumnWire_groupAt wire).symm.trans found)
        subst same
        exact wire
      · simp [throw, throwThe, MonadExceptOf.throw] at read

/-- The codec derivation built from a successful open and complete group read. -/
def derivation_of_read {limits : Ordered.Gzip.Limits} {source : Silmaril.Formats.Bytes}
    {checked : Ordered.Checked} {groups : List (Scan.Columns checked.schema Value)}
    (opened : Ordered.openFile limits.base.base source = .ok checked)
    (read : (List.range checked.snapshot.groupCount).mapM (readGroup checked limits) = .ok groups) :
    Derivation limits source ⟨checked.schema, (groups.map AlignedColumns.toRows).flatten⟩ :=
  have paired : List.Forall₂ (fun index columns => readGroup checked limits index = .ok columns)
      (List.range checked.snapshot.groupCount) groups :=
    (List.mapM_eq_ok_iff_forall₂).mp read
  have groupCount : groups.length = checked.snapshot.groupCount :=
    paired.length_eq.symm.trans List.length_range
  { snapshot := checked.snapshot
    checked := Ordered.openFile_snapshot opened
    root := checked.root
    leaves := checked.leaves
    shape := checked.shape
    flat := checked.flat
    coverage := checked.boundLength.symm
    bindings := checked.binding
    positions := fun i => checked.positions i.val i.isLt
    groups := groups
    groupCount := groupCount
    groupWire := fun index bound =>
      readGroup_wire (by
        simpa using paired.get (by simpa [groupCount] using bound) bound)
    rows := rfl }

theorem readFile_valid {limits : Ordered.Gzip.Limits} {source : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (read : readFile limits source = .ok table) :
    Ordered.Gzip.valid source table := by
  unfold readFile at read
  cases opened : Ordered.openFile limits.base.base source with
  | error _ => simp [opened, bind, Except.bind, Except.mapError] at read
  | ok checked =>
    cases groupsRead : (List.range checked.snapshot.groupCount).mapM (readGroup checked limits) with
    | error _ => simp [opened, groupsRead, bind, Except.bind, Except.mapError] at read
    | ok groups =>
      simp only [opened, groupsRead, bind, Except.bind, Except.mapError, pure, Except.pure,
        Except.ok.injEq] at read
      subst read
      exact ⟨limits, ⟨derivation_of_read opened groupsRead⟩⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Gzip
