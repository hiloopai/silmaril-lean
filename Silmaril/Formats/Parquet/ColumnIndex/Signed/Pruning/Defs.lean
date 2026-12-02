module

public import Silmaril.Formats.Parquet.ColumnIndex.Signed.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Defs

/-! Query-time page omission for one checked flat signed INT32 column in one group. -/

public section

namespace Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning

open Silmaril.Relational
open Arrow.Dictionary.Stream.Mixed
open FlatProjection.Events.Logical (Schema Stream scanInt32)
open Snapshot.FlatInt32.Pruning (Comparison Query)

inductive Error where
  | read (cause : FlatColumn.Error FlatScan.AdapterError)
  | diagnostic (cause : Signed.Error)
  | missingIndex
  deriving DecidableEq, Repr

variable {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}

/-- The certificate fixes the immutable column binding, group and reader
limits. Only the index, bounds and original column metadata survive
preparation. Decoded slots occur only in an erased success witness. -/
structure Checked (limits : Limits) (binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩)
    (group : Nat) where
  private mk ::
  private index : ColumnIndex.Index
  private bounds : List (Option Bounds)
  private column : Footer.ColumnChunk
  private selected : ∃ original, snapshot.groupAt group = some original ∧
    original.columns[binding.columnOrdinal]? = some column
  private certified : ∃ slots,
    readFull limits binding group = .ok slots ∧
    ColumnIndex.validate limits.indexFraming snapshot group binding.columnOrdinal = .ok (some index) ∧
    check index (splitPages index.offsetIndex.pages slots) = .ok bounds

/-- Pay the full column read before checking the exact checked index and
signed containment. Failures, including absent or unusable indexes, refuse a
certificate. The ordinary reader remains available for those inputs. -/
def prepare (limits : Limits) (binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩)
    (group : Nat) : Except Error (Checked limits binding group) := do
  match full : readFull limits binding group with
  | .error cause => throw (.read cause)
  | .ok slots =>
    match indexed : ColumnIndex.validate limits.indexFraming snapshot group binding.columnOrdinal with
    | .error cause => throw (.diagnostic (.index cause))
    | .ok none => throw .missingIndex
    | .ok (some index) =>
      (checkOrder limits.index.offsetIndex.snapshot.footer snapshot binding).mapError
        (Error.diagnostic ∘ Signed.Error.order)
      match verified : check index (splitPages index.offsetIndex.pages slots) with
      | .error cause => throw (.diagnostic cause)
      | .ok bounds =>
        match located : snapshot.groupAt group with
        | none => throw (.read (.groupIndex group))
        | some original =>
          match chosen : original.columns[binding.columnOrdinal]? with
          | none => throw (.read (.column group binding.columnOrdinal name .missing))
          | some column =>
            return ⟨index, bounds, column, ⟨original, located, chosen⟩, ⟨slots, full, indexed, verified⟩⟩

/-- The schema supplied to the shared logical query. The selected leaf is
always logical column zero, regardless of its original physical ordinal. -/
def schema (name : String) : Schema := ⟨1, fun _ => (name, .int32)⟩

private def rows (name : String) (slots : Slots) : Scan.Table (schema name) Values.Events.Cell :=
  slots.map fun slot _ => slot.map Arrow.Value.int32

private abbrev PagePlan := (OffsetIndex.Entry × Option Bounds) × Nat

private def keep (query : Query) (page : PagePlan) : Bool :=
  match page.1.2 with
  | none => false
  | some bound => !query.excludes ⟨bound.lower, bound.upper⟩

variable {limits : Limits} {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩} {group : Nat}

private def Checked.pages (checked : Checked limits binding group) : List PagePlan :=
  (checked.index.offsetIndex.pages.zip checked.bounds).zipIdx

/-- Original page ordinals and their full group-relative row windows, in
file order. A verified all-null page always contributes no true row. -/
def Checked.retainedPages (checked : Checked limits binding group) (comparison : Comparison)
    (value : Int32) : List (Nat × OffsetIndex.Entry) :=
  (checked.pages.filter (keep ⟨0, comparison, value⟩)).map fun page => (page.2, page.1.1)

private def sourceError (binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩)
    (group : Nat) (cause : FlatColumn.Error FlatScan.AdapterError) :
    FlatProjection.Events.Logical.Error Unit :=
  .parquet (.column group 0 binding.columnOrdinal (.int32 cause))

private def readPage (metadata : Footer.ColumnMetadata) (limits : Limits)
    (binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩) (group : Nat) (page : PagePlan) :
    Except (FlatProjection.Events.Logical.Error Unit) (Scan.Table (schema name) Values.Events.Cell) :=
  let frame := page.1.1.frame
  ((decodePage limits.scalar layout binding.leaf metadata frame.value
      (FlatColumn.frameBody snapshot.bytes frame)).map (rows name)).mapError fun cause =>
    sourceError binding group (.page group binding.columnOrdinal name page.2 frame.header.start (.decode cause))

private def Checked.source (checked : Checked limits binding group) :
    Reader.Source PagePlan (schema name) Values.Events.Cell (FlatProjection.Events.Logical.Error Unit) :=
  ⟨checked.pages, readPage checked.column.metadata limits binding group, fun _ => .ok ()⟩

/-- After preparation, only retained original page bodies reach the shared
scalar callback. Apply the shared logical predicate before projection. -/
def Checked.scan (checked : Checked limits binding group) (comparison : Comparison) (value : Int32)
    (projection : (s : Schema) → Scan.Projection s) : Stream Unit :=
  let query : Query := ⟨0, comparison, value⟩
  let source := checked.source
  scanInt32 (Reader.readAll (.ok ⟨schema name, { source with groups := source.groups.filter (keep query) }⟩))
    query projection

private def fullSource (limits : Limits) (binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩)
    (group : Nat) : Reader.Source Unit (schema name) Values.Events.Cell
      (FlatProjection.Events.Logical.Error Unit) :=
  ⟨[()], fun _ => ((readFull limits binding group).map (rows name)).mapError (sourceError binding group),
    fun _ => .ok ()⟩

/-- The same full selected-column decoder, with no page omission. Its
physical decode failures are observable without preparing a certificate. -/
def reference (limits : Limits) (binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩)
    (group : Nat) (comparison : Comparison) (value : Int32)
    (projection : (s : Schema) → Scan.Projection s) : Stream Unit :=
  scanInt32 (Reader.readAll (.ok ⟨schema name, fullSource limits binding group⟩))
    ⟨0, comparison, value⟩ projection

end Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning
