module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Defs

/-! Ordered selective mixed queries on the footer groups of one checked snapshot. -/

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups

open Silmaril.Relational
open Arrow.RowSlice (Window)
open Snapshot.FlatInt32.Pruning (Comparison)
open FlatColumn.Window

structure Limits where
  group : Query.Limits := {}
  maxPreparationWork : Nat := 256 * 1024 * 1024

inductive Error where
  | openFile (cause : Query.Error)
  | preparationLimit (maximum actual : Nat)
  | prepareGroup (ordinal : Nat) (cause : Query.Error)
  | projectionLimit (maximum actual : Nat)
  | queryLimit (maximum actual : Nat)
  | queryGroup (ordinal : Nat) (cause : Query.Error)
  deriving DecidableEq, Repr

namespace Internal

def extent (snapshot : Snapshot.Checked) (span : Option Footer.Span) : Nat :=
  span.elim snapshot.bytes.length (fun s => s.stop - s.start)

def indexedExtent (snapshot : Snapshot.Checked) (offset length : Option Int) : Nat :=
  match offset, length with
  | some offset, some length => extent snapshot (Footer.checkDataSpan snapshot.footer.start offset length)
  | _, _ => 0

/-- Charge each selected span for the ordinary, signed and selective passes.
    An unusable chunk extent is charged at file size and left to the reader's
    original admission checks. -/
def preparationGroupWork (pair : Pair) (ordinal : Nat) : Nat :=
  let snapshot := pair.snapshot
  let footer := snapshot.footer.stop - snapshot.footer.start
  let original := snapshot.groupAt ordinal
  let number := original.bind (fun row => row.columns[pair.number.columnOrdinal]?)
  let text := original.bind (fun row => row.columns[pair.text.columnOrdinal]?)
  let chunk := fun column : Option Footer.ColumnChunk =>
    extent snapshot (column.bind (fun c => Page.columnSpan snapshot.footer.start c.metadata))
  let indexBytes := number.elim 0 fun column =>
    indexedExtent snapshot column.columnIndexOffset column.columnIndexLength +
    indexedExtent snapshot column.offsetIndexOffset column.offsetIndexLength
  1 + 5 * (original.map (·.numRows.toNat)).getD 0 +
    5 * chunk number + 3 * chunk text + footer + indexBytes

abbrev Group (limits : Query.Limits) (pair : Pair) :=
  (ordinal : Nat) × {p : Query.Prepared limits ordinal // p.pair = pair}

def prepareGroups (limits : Query.Limits) (pair : Pair) :
    (indices : List Nat) → Except Error {entries : List (Group limits pair) // entries.map Sigma.fst = indices}
  | [] => .ok ⟨[], rfl⟩
  | ordinal :: rest => do
    let first ← (preparePair limits pair ordinal).mapError (.prepareGroup ordinal)
    let ⟨tail, ordinals⟩ ← prepareGroups limits pair rest
    return ⟨⟨ordinal, first⟩ :: tail, by simp [ordinals]⟩

end Internal

/-- The selected source, footer and typed bindings are shared by every group. -/
structure Prepared (limits : Limits) where
  private mk ::
  pair : Pair
  private groups : List (Internal.Group limits.group pair)
  private ordered : groups.map Sigma.fst = pair.native.indices
  preparationWork : Nat
  preparation_le : preparationWork ≤ limits.maxPreparationWork

/-- Open once and charge the complete admission schedule before decoding any
    selected body. Preparation still reads every original selected body. -/
def prepare (limits : Limits) (source : Bytes) (numberOrdinal textOrdinal : Nat) :
    Except Error (Prepared limits) := do
  if limits.maxPreparationWork < source.length then
    throw (.preparationLimit limits.maxPreparationWork source.length)
  let pair ← (Pair.openFile limits.group.reader source numberOrdinal textOrdinal).mapError .openFile
  let work := source.length + (pair.native.indices.map (Internal.preparationGroupWork pair)).sum
  if over : limits.maxPreparationWork < work then
    throw (.preparationLimit limits.maxPreparationWork work)
  else
    let ⟨groups, ordered⟩ ← Internal.prepareGroups limits.group pair pair.native.indices
    return ⟨pair, groups, ordered, work, Nat.le_of_not_gt over⟩

structure Visit where
  ordinal : Nat
  /-- Half-open, group-relative absolute row intervals. -/
  windows : List Window
  /-- Actual predicate and UTF-8 body callbacks per retained interval. -/
  decodedPages : List (List Nat × List Nat)

structure Result where
  stream : Logical.Stream Unit
  groups : List Visit
  work : Nat
  windows : Nat

variable {limits : Limits}

def Prepared.reference (prepared : Prepared limits) (comparison : Comparison)
    (value : Int32) (selection : Selection) : Logical.Stream Unit :=
  Logical.scanInt32 (Logical.ofParquet (.ok
    ⟨prepared.pair.native.schema, prepared.pair.native.trace limits.group.reader⟩))
    ⟨0, comparison, value⟩ selection

namespace Internal

variable {groupLimits : Query.Limits} {pair : Pair} {comparison : Comparison} {value : Int32} {selection : Selection}

structure Scheduled (limits : Query.Limits) (pair : Pair) (comparison : Comparison)
    (value : Int32) (selection : Selection) where
  group : Group limits pair
  budget : Selective.Limits
  request : Request group.2.val budget comparison value selection

def Scheduled.work (scheduled : Scheduled groupLimits pair comparison value selection) : Nat :=
  1 + scheduled.request.work

def Scheduled.windows (scheduled : Scheduled groupLimits pair comparison value selection) : Nat :=
  scheduled.request.windows.length

def schedule (comparison : Comparison) (value : Int32) (selection : Selection) :
    Selective.Limits → List (Group groupLimits pair) →
      Except Error (List (Scheduled groupLimits pair comparison value selection))
  | _, [] => .ok []
  | budget, group :: rest => do
    if budget.maxWork = 0 then throw (.queryGroup group.1 (.workLimit 0 1))
    let localBudget := { budget with maxWork := budget.maxWork - 1 }
    let request ← (group.2.val.plan localBudget comparison value selection).mapError (.queryGroup group.1)
    let remaining : Selective.Limits :=
      ⟨budget.maxWindows - request.windows.length, localBudget.maxWork - request.work⟩
    return ⟨group, localBudget, request⟩ :: (← schedule comparison value selection remaining rest)

structure Completed (pair : Pair) where
  batches : List pair.Batch
  visit : Visit

def Scheduled.execute (scheduled : Scheduled groupLimits pair comparison value selection) :
    Except Error (Completed pair) := do
  let group := scheduled.group
  let output ← (group.2.val.execute scheduled.request).mapError (.queryGroup group.1)
  return ⟨group.2.property ▸ output.batches,
    ⟨group.1, scheduled.request.windows, output.decodedPages⟩⟩

end Internal

/-- Complete all budget preflights, then decode the retained schedules in
    footer order and apply the existing nullable filter and ordered projection. -/
def Prepared.run (prepared : Prepared limits) (budget : Selective.Limits)
    (comparison : Comparison) (value : Int32) (selection : Selection) : Except Error Result := do
  let width := (selection prepared.pair.logical.schema).width
  if limits.group.reader.primitive.maxFields < width then
    throw (.projectionLimit limits.group.reader.primitive.maxFields width)
  let schemaWork := 1 + width
  if budget.maxWork < schemaWork then throw (.queryLimit budget.maxWork schemaWork)
  let remaining := { budget with maxWork := budget.maxWork - schemaWork }
  let schedule ← Internal.schedule comparison value selection remaining prepared.groups
  let completed ← schedule.mapM Internal.Scheduled.execute
  let stream := Logical.scanInt32 (prepared.pair.normalize (completed.flatMap Internal.Completed.batches))
    ⟨0, comparison, value⟩ selection
  return ⟨stream, completed.map Internal.Completed.visit,
    schemaWork + (schedule.map Internal.Scheduled.work).sum, (schedule.map Internal.Scheduled.windows).sum⟩

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups
