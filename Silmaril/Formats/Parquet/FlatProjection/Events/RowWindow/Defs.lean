module

public import Silmaril.Formats.Arrow.RowSlice.Defs
public import Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Defs

/-! Assemble group-relative windows over a checked mixed batch's independent page cuts. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow

open Silmaril.Relational
open Arrow.RowSlice (Window)

structure Limits where
  reader : Events.Limits := {}
  maxWindows : Nat := 1024
  maxAssemblyWork : Nat := 1024 * 1024

inductive Error where
  | source (cause : Events.Error)
  | windowLimit (maximum actual : Nat)
  | bounds (window first stop rows : Nat)
  | unsupportedKind (position : Nat)
  | chunk (group position ordinal : Nat)
  | framing (group position ordinal : Nat) (cause : Page.Error)
  | coverage (group position ordinal expected actual : Nat)
  | assemblyLimit (maximum actual : Nat)
  deriving DecidableEq, Repr

/-- Traverse the selected column's own page lengths. Each clip is local to
its page, and the remaining request advances by that page's row count. -/
def assemble {α : Type} (window : Window) (slots : List α) : List Nat → List α
  | [] => []
  | count :: cuts =>
    window.select (slots.take count) ++ assemble (window.after count) (slots.drop count) cuts

/-- Reframe the original selected chunk with the same page limits as the
mixed Events reader. Used after a successful read of that same group. -/
def frameCuts (checked : Events.Checked) (limits : Events.Limits) (group : Nat)
    (position : Fin checked.width) : Except Error (List Nat) := do
  let bound := checked.bindings position
  if let .timestamp _ := bound then throw (.unsupportedKind position.val)
  let ordinal := bound.ordinal
  let some original := checked.snapshot.groupAt group | throw (.source (.groupIndex group))
  let failure := Error.chunk group position.val ordinal
  let some column := original.columns[ordinal]? | throw failure
  let some chunk := Page.columnSpan checked.snapshot.footer.start column.metadata | throw failure
  let frames ← (Page.readChunk limits.primitive.column.column.framing checked.snapshot.bytes chunk).mapError
    (.framing group position.val ordinal)
  return frames.map (FlatColumn.pageSlots ∘ Page.Frame.value)

def checkedCuts (checked : Events.Checked) (limits : Events.Limits) (group rows : Nat)
    (position : Fin checked.width) : Except Error {cuts : List Nat // cuts.sum = rows} := do
  let cuts ← frameCuts checked limits group position
  if covered : cuts.sum = rows then return ⟨cuts, covered⟩
  else throw (.coverage group position.val (checked.bindings position).ordinal rows cuts.sum)

/-- Bound the total assembly traversal over all window/column pairs. The
base unit also charges windows for a zero-column projection. -/
def assemblyWork (windows rows : Nat) (pageCounts : List Nat) : Nat :=
  windows * (1 + pageCounts.sum + pageCounts.length * rows)

def assembleBatch {schema : Scan.Schema String Kind} (batch : Scan.Columns schema Cell)
    (cuts : Fin schema.width → {counts : List Nat // counts.sum = batch.rowCount})
    (window : Window) (failure : (i : Fin schema.width) → Nat → Error) :
    Except Error (Scan.Columns schema Cell) := do
  let rows := window.keptCount batch.rowCount
  let columns ← sequence (α := fun i => Column (schema.kind i).2 rows) fun i => do
    let values := assemble window (batch.values i) (cuts i).val
    if covered : values.length = rows then return ⟨values, covered⟩
    else throw (failure i values.length)
  return ⟨rows, fun i => (columns i).val, fun i => (columns i).property⟩

/-- Exhaust the original selected group before applying the windows. The
source's first error retains its original group, field and decoder payload.
Window order and multiplicity are caller-controlled. All endpoints must
lie inside the group. Reframing and assembly run on the captured bytes. -/
def readWindows (checked : Events.Checked) (limits : Limits) (group : Nat)
    (windows : List Window) : Except Error (List (Scan.Columns checked.schema Cell)) := do
  if limits.reader.primitive.maxFields < checked.width then
    throw (.source (.fieldLimit limits.reader.primitive.maxFields checked.width))
  if limits.maxWindows < windows.length then throw (.windowLimit limits.maxWindows windows.length)
  let batch ← (checked.readGroup limits.reader group).mapError .source
  windows.zipIdx.forM fun (window, i) =>
    let stop := window.offset + window.length
    if batch.rowCount < stop then throw (.bounds i window.offset stop batch.rowCount) else pure ()
  let cuts ← sequence (checkedCuts checked limits.reader group batch.rowCount)
  let work := assemblyWork windows.length batch.rowCount (List.ofFn fun i => (cuts i).val.length)
  if limits.maxAssemblyWork < work then throw (.assemblyLimit limits.maxAssemblyWork work)
  windows.mapM fun window =>
    assembleBatch batch cuts window fun i actual =>
      .coverage group i.val (checked.bindings i).ordinal (window.keptCount batch.rowCount) actual

open Snapshot.FlatInt32.Pruning (Comparison)

/-- Convert the signed predicate's ordered, group-relative page intervals
into the shared row-slice requests. -/
def retainedWindows {snapshot : Snapshot.Checked} {group : Nat} {name : String}
    {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩}
    {predicateLimits : ColumnIndex.Signed.Limits}
    (predicate : ColumnIndex.Signed.Pruning.Checked predicateLimits binding group)
    (comparison : Comparison) (value : Int32) : List Window :=
  (predicate.retainedPages comparison value).map fun (_, page) =>
    ⟨page.location.firstRow, page.rowCount⟩

/-- Use the signed predicate's retained page intervals in the same immutable
snapshot and footer group. Each output column uses its independent page cuts. -/
def readRetained (checked : Events.Checked) (limits : Limits) {group : Nat} {name : String}
    {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding checked.snapshot ⟨name, .int32, layout⟩}
    {predicateLimits : ColumnIndex.Signed.Limits}
    (predicate : ColumnIndex.Signed.Pruning.Checked predicateLimits binding group)
    (comparison : Comparison) (value : Int32) :
    Except Error (List (Scan.Columns checked.schema Cell)) :=
  readWindows checked limits group (retainedWindows predicate comparison value)

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow
