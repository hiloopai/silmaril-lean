module

public import Silmaril.Formats.Arrow.RowSlice.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Window.Defs

/-! Selective repeat reads over a fully checked flat column in one immutable group. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Window.Selective

open Arrow.RowSlice (Window)

structure Limits where
  maxWindows : Nat := 1024
  maxWork : Nat := 64 * 1024 * 1024

inductive Error (ε : Type) where
  | source (cause : FlatColumn.Error ε)
  | geometry (cause : OffsetIndex.Error)
  | windowLimit (maximum actual : Nat)
  | bounds (request first stop rows : Nat)
  | workLimit (maximum actual : Nat)
  deriving DecidableEq, Repr

variable {snapshot : Snapshot.Checked} {selection : Selection} {α ε : Type}
variable {binding : Binding snapshot selection} {limits : FlatColumn.Limits} {policy : Policy}
variable {decode : DecodePage α ε} {group : Nat}

/-- Derive locations from original frames in chunk order. No footer index
claim participates in locating, dropping or decoding a page. -/
def locations (first : Nat) : List Page.Frame → List OffsetIndex.Location
  | [] => []
  | frame :: frames =>
    ⟨frame.header.start, frame.payload.stop - frame.header.start, first⟩ ::
      locations (first + pageSlots frame.value) frames

/-- Every original body succeeded under the exact checked binding, callback
and limits. The runtime plan retains only metadata and verified extents. -/
structure Prepared (binding : Binding snapshot selection) (limits : FlatColumn.Limits)
    (policy : Policy) (decode : DecodePage α ε) (group : Nat) where
  private mk ::
  rowCount : Nat
  pages : List OffsetIndex.Entry
  private column : Footer.ColumnChunk
  private admitted : ∃ original chunk frames slots,
    readColumn binding limits policy decode group = .ok slots ∧
    snapshot.groupAt group = some original ∧
    original.columns[binding.columnOrdinal]? = some column ∧
    Page.columnSpan snapshot.footer.start column.metadata = some chunk ∧
    Page.readChunk limits.framing snapshot.bytes chunk = .ok frames ∧
    rowCount = original.numRows.toNat ∧
    OffsetIndex.matchPages rowCount (locations 0 frames) frames = .ok pages

/-- Validate the complete original column before establishing row extents
from headers. Reuse the OffsetIndex extent/row checker on the derived
locations. A zero-row group with no pages can admit an empty plan. -/
def prepare (binding : Binding snapshot selection) (limits : FlatColumn.Limits)
    (policy : Policy) (decode : DecodePage α ε) (group : Nat) :
    Except (Error ε) (Prepared binding limits policy decode group) := do
  match full : readColumn binding limits policy decode group with
  | .error cause => throw (.source cause)
  | .ok slots =>
    match selected : snapshot.groupAt group with
    | none => throw (.source (.groupIndex group))
    | some original =>
      let failure := FlatColumn.Error.column group binding.columnOrdinal selection.name
      match found : original.columns[binding.columnOrdinal]? with
      | none => throw (.source (failure .missing))
      | some column =>
        match ranged : Page.columnSpan snapshot.footer.start column.metadata with
        | none => throw (.source (failure .bounds))
        | some chunk =>
          match framed : Page.readChunk limits.framing snapshot.bytes chunk with
          | .error cause => throw (.source (failure (.framing cause)))
          | .ok frames =>
            let rows := original.numRows.toNat
            match matched : OffsetIndex.matchPages rows (locations 0 frames) frames with
            | .error cause => throw (.geometry cause)
            | .ok pages =>
              return ⟨rows, pages, column, ⟨original, chunk, frames, slots, full, selected,
                found, ranged, framed, rfl, matched⟩⟩

structure Piece where
  page : OffsetIndex.Entry
  ordinal : Nat
  window : Window

/-- Select nonempty page-local windows in original order. Carry original page
ordinals for the checked callback and for observing actual body decodes. -/
def pieces (window : Window) (ordinal : Nat) : List OffsetIndex.Entry → List Piece
  | [] => []
  | entry :: rest =>
    let later := pieces (window.after entry.rowCount) (ordinal + 1) rest
    let count := window.keptCount entry.rowCount
    if count = 0 then later else ⟨entry, ordinal, window⟩ :: later

def Piece.work (piece : Piece) : Nat :=
  let header := piece.page.frame.value
  1 + piece.page.rowCount + header.compressedSize + header.uncompressedSize

structure Result (α : Type) where
  slots : List (Option α)
  /-- Original ordinals of successful body callbacks, in execution order. -/
  decodedPages : List Nat
  deriving DecidableEq, Repr

private def Prepared.readPiece (prepared : Prepared binding limits policy decode group)
    (piece : Piece) : Except (Error ε) (Result α) :=
  let frame := piece.page.frame
  let cause := fun reason =>
    Error.source (.page group binding.columnOrdinal selection.name piece.ordinal frame.header.start (.decode reason))
  (decode binding.leaf prepared.column.metadata frame.value (frameBody snapshot.bytes frame)).mapError cause
    |>.map fun slots => ⟨piece.window.select slots, [piece.ordinal]⟩

/-- Traverse the admitted pieces at most once for this window. Report each
page only after its original body callback succeeds. -/
private def Prepared.readPieces (prepared : Prepared binding limits policy decode group)
    (plan : List Piece) : Except (Error ε) (Result α) := do
  let parts ← plan.mapM prepared.readPiece
  return ⟨parts.flatMap Result.slots, parts.flatMap Result.decodedPages⟩

/-- Preflight charge for visiting all original page entries for each request. -/
def planningWork (pages : List OffsetIndex.Entry) (windows : List Window) : Nat :=
  windows.length * (1 + pages.length)

/-- Charge a scheduled decoder call for its original slots and body sizes. -/
def scheduledWork (plans : List (List Piece)) : Nat :=
  plans.foldl (fun total plan => plan.foldl (fun total piece => total + piece.work) total) 0

/-- The same planning and body charge used by the prepared reader. -/
def queryWork (pages : List OffsetIndex.Entry) (windows : List Window) : Nat :=
  planningWork pages windows + scheduledWork (windows.map fun window => pieces window 0 pages)

/-- Charge planning across every request, then charge every scheduled body
using its original physical and decoded sizes and slot count. Repeated
requests spend their own budget. All checks precede body callbacks. -/
def Prepared.read (prepared : Prepared binding limits policy decode group)
    (budget : Limits) (windows : List Window) : Except (Error ε) (List (Result α)) := do
  if budget.maxWindows < windows.length then
    throw (.windowLimit budget.maxWindows windows.length)
  let planning := planningWork prepared.pages windows
  if budget.maxWork < planning then throw (.workLimit budget.maxWork planning)
  windows.zipIdx.forM fun (window, request) =>
    let stop := window.offset + window.length
    if prepared.rowCount < stop then throw (.bounds request window.offset stop prepared.rowCount) else pure ()
  let plans := windows.map fun window => pieces window 0 prepared.pages
  let work := planning + scheduledWork plans
  if budget.maxWork < work then throw (.workLimit budget.maxWork work)
  plans.mapM prepared.readPieces

end Silmaril.Formats.Parquet.FlatColumn.Window.Selective
