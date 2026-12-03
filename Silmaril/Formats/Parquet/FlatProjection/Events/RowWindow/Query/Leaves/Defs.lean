module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Defs

/-! Prepared ordered flat INT32/UTF-8 leaves on a single checked Parquet snapshot. -/

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves

open Silmaril.Relational
open Arrow.RowSlice (Window)
open FlatColumn.Window
open Snapshot.FlatInt32.Pruning (Comparison)

abbrev Limits := Groups.Limits
abbrev Batch (checked : Events.Checked) := Scan.Columns checked.schema Cell

inductive Error where
  | source (cause : Events.Error)
  | duplicateOrdinal
  | duplicateName
  | predicateKind
  | unsupportedKind (position ordinal : Nat)
  | preparationLimit (maximum actual : Nat)
  | predicate (group : Nat) (cause : ColumnIndex.Signed.Pruning.Error)
  | int32 (group position ordinal : Nat) (cause : Selective.Error FlatScan.AdapterError)
  | bytes (group position ordinal : Nat) (cause : Selective.Error Plain.ByteArray.File.PageError)
  | utf8 (group position ordinal : Nat) (cause : Plain.ByteArray.Utf8.Error)
  | alignment (group position ordinal : Nat)
  | projectionLimit (maximum actual : Nat)
  | windowLimit (maximum actual : Nat)
  | queryLimit (maximum actual : Nat)
  deriving DecidableEq, Repr

namespace Internal

abbrev ColumnLimits (limits : Query.Limits) := limits.reader.primitive.column.column

inductive Leaf (limits : Query.Limits) {snapshot : Snapshot.Checked} (group : Nat) :
    Bound snapshot → Type where
  | int32 {name layout} {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩}
      (plan : Selective.Prepared binding (ColumnLimits limits) Plain.ByteArray.File.policy
        (Int32ByteArrayGroup.decodeInt32 limits.reader.primitive.column layout) group) :
      Leaf limits group (.int32 name layout binding)
  | utf8 {name layout} {binding : FlatColumn.Binding snapshot ⟨name, .byteArray, layout⟩}
      {annotation : Plain.ByteArray.Utf8.Annotation}
      (plan : Selective.Prepared binding (ColumnLimits limits) Plain.ByteArray.File.policy
        (Int32ByteArrayGroup.decodeByteArray limits.reader.primitive.column layout) group) :
      Leaf limits group (.utf8 name layout binding annotation)

variable {limits : Query.Limits} {snapshot : Snapshot.Checked} {group : Nat} {bound : Bound snapshot}

def Leaf.prepare (limits : Query.Limits) (group position : Nat) :
    (bound : Bound snapshot) → Except Error (Leaf limits group bound)
  | .int32 _ layout binding =>
    (Selective.prepare binding (ColumnLimits limits) Plain.ByteArray.File.policy
      (Int32ByteArrayGroup.decodeInt32 limits.reader.primitive.column layout) group
      |>.mapError (.int32 group position binding.columnOrdinal)).map Leaf.int32
  | .utf8 _ layout binding _ =>
    (Selective.prepare binding (ColumnLimits limits) Plain.ByteArray.File.policy
      (Int32ByteArrayGroup.decodeByteArray limits.reader.primitive.column layout) group
      |>.mapError (.bytes group position binding.columnOrdinal)).map Leaf.utf8
  | .timestamp binding => .error (.unsupportedKind position (Bound.timestamp binding).ordinal)

def Leaf.pages : Leaf limits group bound → List OffsetIndex.Entry
  | .int32 plan => plan.pages
  | .utf8 plan => plan.pages

/-- One clipped column and the original ordinals of successful body callbacks. -/
abbrev Slots (bound : Bound snapshot) := List (Option (Cell bound.field.2)) × List Nat

def Leaf.read (position : Nat) (budget : Selective.Limits) (window : Window) :
    Leaf limits group bound → Except Error (Slots bound)
  | .int32 plan => do
    let [part] ← (plan.read budget [window]).mapError (.int32 group position bound.ordinal)
      | throw (.alignment group position bound.ordinal)
    return (part.slots, part.decodedPages)
  | .utf8 plan => do
    let [part] ← (plan.read budget [window]).mapError (.bytes group position bound.ordinal)
      | throw (.alignment group position bound.ordinal)
    let values ← (Plain.ByteArray.Utf8.decodeSlots group part.slots).mapError
      (.utf8 group position bound.ordinal)
    return (values, part.decodedPages)

structure Predicate (checked : Events.Checked) where
  position : Fin checked.width
  name : String
  layout : FlatColumn.Layout
  binding : FlatColumn.Binding checked.snapshot ⟨name, .int32, layout⟩
  selected : checked.bindings position = .int32 name layout binding

def Predicate.bind (checked : Events.Checked) : Except Error (Predicate checked) := do
  if positive : 0 < checked.width then
    let i : Fin checked.width := ⟨0, positive⟩
    match selected : checked.bindings i with
    | .int32 name layout binding => return ⟨i, name, layout, binding, selected⟩
    | _ => throw .predicateKind
  else throw .predicateKind

structure Group (limits : Query.Limits) (checked : Events.Checked) (predicate : Predicate checked) where
  ordinal : Nat
  signed : ColumnIndex.Signed.Pruning.Checked limits.signed predicate.binding ordinal
  leaves : (i : Fin checked.width) → Leaf limits ordinal (checked.bindings i)
  full : ∃ batch, checked.readGroup limits.reader ordinal = .ok batch

def Group.prepare (limits : Query.Limits) {checked : Events.Checked} (predicate : Predicate checked)
    (ordinal : Nat) : Except Error {group : Group limits checked predicate // group.ordinal = ordinal} := do
  match full : checked.readGroup limits.reader ordinal with
  | .error cause => throw (.source cause)
  | .ok batch =>
    let signed ← (ColumnIndex.Signed.Pruning.prepare limits.signed predicate.binding ordinal).mapError
      (.predicate ordinal)
    let leaves ← sequence (α := fun i => Leaf limits ordinal (checked.bindings i)) fun i =>
      Leaf.prepare limits ordinal i.val (checked.bindings i)
    return ⟨⟨ordinal, signed, leaves, ⟨batch, full⟩⟩, rfl⟩

def preparationGroupWork (checked : Events.Checked) (predicate : Predicate checked)
    (ordinal : Nat) : Nat :=
  let snapshot := checked.snapshot
  let original := snapshot.groupAt ordinal
  let column := fun i => original.bind (fun rg => rg.columns[i]?)
  let chunk := fun i => Groups.Internal.extent snapshot
    ((column i).bind fun col => Page.columnSpan snapshot.footer.start col.metadata)
  let number := predicate.binding.columnOrdinal
  let indexBytes := (column number).elim 0 fun col =>
    Groups.Internal.indexedExtent snapshot col.columnIndexOffset col.columnIndexLength +
    Groups.Internal.indexedExtent snapshot col.offsetIndexOffset col.offsetIndexLength
  let selected := List.ofFn fun i : Fin checked.width => chunk (checked.bindings i).ordinal
  1 + (2 + 3 * checked.width) * (original.map (·.numRows.toNat)).getD 0 +
    3 * selected.sum + 2 * chunk number + (snapshot.footer.stop - snapshot.footer.start) + indexBytes

def prepareGroups (limits : Query.Limits) {checked : Events.Checked} (predicate : Predicate checked) :
    (ordinals : List Nat) →
      Except Error {groups : List (Group limits checked predicate) // groups.map Group.ordinal = ordinals}
  | [] => .ok ⟨[], rfl⟩
  | ordinal :: tail => do
    let ⟨first, selected⟩ ← Group.prepare limits predicate ordinal
    let ⟨rest, ordered⟩ ← prepareGroups limits predicate tail
    return ⟨first :: rest, by simp [selected, ordered]⟩

end Internal

/-- All selected fields, limits and footer ordinals refer to one immutable input.
    The reference group reads are erased witnesses of successful preparation. -/
structure Prepared (limits : Limits) where
  private mk ::
  checked : Events.Checked
  predicate : Internal.Predicate checked
  logical : Logical.Binding checked.schema
  normalized : Logical.bind checked.schema = .ok logical
  groups : List (Internal.Group limits.group checked predicate)
  ordered : groups.map Internal.Group.ordinal = checked.indices
  preparationWork : Nat
  preparation_le : preparationWork ≤ limits.maxPreparationWork

/-- The input leaf array has the signed predicate first. Later positions are
    additional flat Int32 or annotated UTF-8 leaves. Logical projection may
    reorder or omit any position after the nullable filter. -/
def prepare (limits : Limits) (source : Bytes) (ordinals : Array Nat) :
    Except Error (Prepared limits) := do
  let opening := (1 + ordinals.size) * source.length + ordinals.size * ordinals.size
  if limits.maxPreparationWork < opening then throw (.preparationLimit limits.maxPreparationWork opening)
  if ¬ ordinals.toList.Nodup then throw .duplicateOrdinal
  let checked ← (Events.openFile limits.group.reader source ordinals).mapError .source
  let predicate ← Internal.Predicate.bind checked
  if predicate.position.val ≠ 0 then throw .predicateKind
  if ¬ (List.ofFn fun i => (checked.schema.kind i).1).Nodup then throw .duplicateName
  match normalized : Logical.bind checked.schema with
  | .error position => throw (.unsupportedKind position
      (if h : position < checked.width then (checked.bindings ⟨position, h⟩).ordinal else 0))
  | .ok logical =>
    let work := opening + (checked.indices.map (Internal.preparationGroupWork checked predicate)).sum
    if over : limits.maxPreparationWork < work then throw (.preparationLimit limits.maxPreparationWork work)
    else
      let ⟨groups, ordered⟩ ← Internal.prepareGroups limits.group predicate checked.indices
      return ⟨checked, predicate, logical, normalized, groups, ordered, work, Nat.le_of_not_gt over⟩


structure Visit where
  ordinal : Nat
  /-- Group-relative absolute half-open intervals, in predicate page order. -/
  windows : List Window
  /-- For each window, actual body callback ordinals in checked leaf order. -/
  decodedPages : List (List (List Nat))

structure Result where
  stream : Logical.Stream Unit
  groups : List Visit
  work : Nat
  /-- A separate window charge for each selected leaf. -/
  windows : Nat

variable {limits : Limits}

def Prepared.reference (prepared : Prepared limits) (comparison : Comparison)
    (value : Int32) (selection : Selection) : Logical.Stream Unit :=
  Logical.scanInt32 (Logical.ofParquet (.ok
    ⟨prepared.checked.schema, prepared.checked.trace limits.group.reader⟩))
    ⟨0, comparison, value⟩ selection

namespace Internal

variable {limits : Query.Limits} {checked : Events.Checked} {predicate : Predicate checked}

structure Schedule (limits : Query.Limits) (checked : Events.Checked) (predicate : Predicate checked)
    (comparison : Comparison) (value : Int32) where
  group : Group limits checked predicate
  windows : List Window
  retained : windows = retainedWindows group.signed comparison value

def Group.schedule (group : Group limits checked predicate) (comparison : Comparison) (value : Int32) :
    Schedule limits checked predicate comparison value :=
  ⟨group, retainedWindows group.signed comparison value, rfl⟩

def Group.decisionWork (group : Group limits checked predicate) : Nat :=
  1 + checked.width + (group.leaves predicate.position).pages.length

variable {comparison : Comparison} {value : Int32}

def Schedule.windowCharge (schedule : Schedule limits checked predicate comparison value) : Nat :=
  schedule.windows.length * checked.width

def Schedule.planning (schedule : Schedule limits checked predicate comparison value) : Nat :=
  (List.ofFn fun i => Selective.planningWork (schedule.group.leaves i).pages schedule.windows).sum

/-- The first planning pass measures pieces. Execution repeats the same visits
    through the existing selective reader. Charge slot assembly and the common
    logical row/filter/projection pass separately. -/
def Schedule.readWork (schedule : Schedule limits checked predicate comparison value)
    (outputWidth : Nat) : Nat :=
  let reads := List.ofFn fun i =>
    (schedule.windows.map fun w => Selective.queryWork (schedule.group.leaves i).pages [w]).sum
  let rows := (schedule.windows.map Window.length).sum
  reads.sum + rows * (rows + 1) * (checked.width + outputWidth)

abbrev WindowResult (checked : Events.Checked) := Batch checked × List (List Nat)

def Group.readColumns (group : Group limits checked predicate) (budget : Selective.Limits)
    (window : Window) : Except Leaves.Error
      ((i : Fin checked.width) → Column (checked.schema.kind i).2 window.length × List Nat) :=
  sequence (α := fun i => Column (checked.schema.kind i).2 window.length × List Nat) fun i => do
    let (slots, callbacks) ← (group.leaves i).read i.val budget window
    if exact : slots.length = window.length then return (⟨slots, exact⟩, callbacks)
    else throw (.alignment group.ordinal i.val (checked.bindings i).ordinal)

def Group.readWindow (group : Group limits checked predicate) (budget : Selective.Limits)
    (window : Window) : Except Leaves.Error (WindowResult checked) := do
  let columns ← group.readColumns budget window
  return (⟨window.length, fun i => (columns i).1.val, fun i => (columns i).1.property⟩,
    List.ofFn fun i => (columns i).2)

structure Completed (checked : Events.Checked) where
  batches : List (Batch checked)
  visit : Visit

def Schedule.execute (schedule : Schedule limits checked predicate comparison value)
    (budget : Selective.Limits) : Except Error (Completed checked) := do
  let outputs ← schedule.windows.mapM (schedule.group.readWindow budget)
  return ⟨outputs.map Prod.fst, ⟨schedule.group.ordinal, schedule.windows, outputs.map Prod.snd⟩⟩

end Internal

def Prepared.normalize (prepared : Prepared limits) (batches : List (Batch prepared.checked)) :
    Logical.Stream Unit :=
  .ok ⟨prepared.logical.schema, ⟨batches.map prepared.logical.batch, .eos⟩⟩

/-- Measure all selected group/leaf schedules before invoking any repeat-read
    body callback. Excluded groups had the same preparation as retained groups. -/
def Prepared.run (prepared : Prepared limits) (budget : Selective.Limits)
    (comparison : Comparison) (value : Int32) (selection : Selection) : Except Error Result := do
  let width := (selection prepared.logical.schema).width
  if limits.group.reader.primitive.maxFields < width then
    throw (.projectionLimit limits.group.reader.primitive.maxFields width)
  let decisions := 1 + width + (prepared.groups.map Internal.Group.decisionWork).sum
  if budget.maxWork < decisions then throw (.queryLimit budget.maxWork decisions)
  let schedules := prepared.groups.map fun group => group.schedule comparison value
  let windows := (schedules.map Internal.Schedule.windowCharge).sum
  if budget.maxWindows < windows then throw (.windowLimit budget.maxWindows windows)
  let planning := decisions + (schedules.map Internal.Schedule.planning).sum
  if budget.maxWork < planning then throw (.queryLimit budget.maxWork planning)
  let work := planning + (schedules.map fun schedule => schedule.readWork width).sum
  if budget.maxWork < work then throw (.queryLimit budget.maxWork work)
  let completed ← schedules.mapM fun schedule => schedule.execute budget
  let batches := completed.flatMap Internal.Completed.batches
  return ⟨Logical.scanInt32 (prepared.normalize batches)
    ⟨0, comparison, value⟩ selection,
    completed.map Internal.Completed.visit, work, windows⟩

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves
