module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Defs

/-! Prepared selective queries for one signed Int32 predicate and one UTF-8 column. -/

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query

open Silmaril.Relational
open Arrow.RowSlice (Window)
open Snapshot.FlatInt32.Pruning (Comparison)
open FlatColumn.Window

structure Limits where
  reader : Events.Limits := {}
  index : ColumnIndex.Limits := {}

def Limits.signed (limits : Limits) : ColumnIndex.Signed.Limits :=
  let column := limits.reader.primitive.column.column
  let scalar := Plain.ByteArray.File.Limits.scalar { column := column }
  ⟨column, scalar, limits.index⟩

inductive Error where
  | source (cause : Events.Error)
  | shape
  | predicateKind
  | textKind
  | predicate (cause : ColumnIndex.Signed.Pruning.Error)
  | number (cause : Selective.Error FlatScan.AdapterError)
  | text (cause : Selective.Error Plain.ByteArray.File.PageError)
  | utf8 (cause : Plain.ByteArray.Utf8.Error)
  | alignment
  | windowLimit (maximum actual : Nat)
  | projectionLimit (maximum actual : Nat)
  | workLimit (maximum actual : Nat)
  deriving DecidableEq, Repr

/-- Both typed bindings refer to the same original immutable file. Logical
input order is the predicate followed by the annotated UTF-8 field. -/
structure Pair where
  snapshot : Snapshot.Checked
  numberName : String
  numberLayout : FlatColumn.Layout
  number : FlatColumn.Binding snapshot ⟨numberName, .int32, numberLayout⟩
  textName : String
  textLayout : FlatColumn.Layout
  text : FlatColumn.Binding snapshot ⟨textName, .byteArray, textLayout⟩
  annotation : Plain.ByteArray.Utf8.Annotation

abbrev Pair.native (pair : Pair) : Events.Checked :=
  ⟨pair.snapshot, 2, Fin.cases (.int32 pair.numberName pair.numberLayout pair.number)
    (fun _ => .utf8 pair.textName pair.textLayout pair.text pair.annotation)⟩

@[expose] def Pair.logical (pair : Pair) : Logical.Binding pair.native.schema :=
  Fin.cases (motive := fun i =>
    Arrow.FieldType × (Cell (pair.native.schema.kind i).2 → Arrow.Value))
    (.int32, Arrow.Value.int32) (fun _ => (.utf8, Arrow.Value.utf8))

abbrev Pair.Batch (pair : Pair) := Scan.Columns pair.native.schema Cell

def Pair.batch (pair : Pair) (numbers : List (Option Int32)) (texts : List (Option String))
    (aligned : texts.length = numbers.length) : pair.Batch :=
  ⟨numbers.length, Fin.cases (motive := fun i => List (Option (Cell (pair.native.schema.kind i).2)))
    numbers (fun _ => texts), Fin.cases rfl (fun _ => aligned)⟩

def Pair.openFile (limits : Events.Limits) (source : Bytes) (numberOrdinal textOrdinal : Nat) :
    Except Error Pair := do
  let opened ← (Events.openFile limits source #[numberOrdinal, textOrdinal]).mapError .source
  if width : 1 < opened.width then
    let .int32 numberName numberLayout number := opened.bindings ⟨0, Nat.zero_lt_of_lt width⟩
      | throw .predicateKind
    let .utf8 textName textLayout text annotation := opened.bindings ⟨1, width⟩
      | throw .textKind
    return ⟨opened.snapshot, numberName, numberLayout, number, textName, textLayout, text, annotation⟩
  else throw .shape

/-- Preparation pays the ordinary mixed read, the signed-index check and
each per-column plan. The decoded group is retained only as a proof. -/
structure Prepared (limits : Limits) (group : Nat) where
  private mk ::
  pair : Pair
  private predicate : ColumnIndex.Signed.Pruning.Checked limits.signed pair.number group
  private numberPlan : Selective.Prepared pair.number limits.signed.column Plain.ByteArray.File.policy
    (ColumnIndex.Signed.decodePage limits.signed.scalar pair.numberLayout) group
  private textPlan : Selective.Prepared pair.text limits.reader.primitive.column.column Plain.ByteArray.File.policy
    (Int32ByteArrayGroup.decodeByteArray limits.reader.primitive.column pair.textLayout) group
  private full : ∃ batch, pair.native.readGroup limits.reader group = .ok batch

/-- Admit an original group on an already opened, typed pair. -/
def preparePair (limits : Limits) (pair : Pair) (group : Nat) :
    Except Error {prepared : Prepared limits group // prepared.pair = pair} := do
  match full : pair.native.readGroup limits.reader group with
  | .error cause => throw (.source cause)
  | .ok batch =>
    let predicate ← (ColumnIndex.Signed.Pruning.prepare limits.signed pair.number group).mapError .predicate
    let numberPlan ← (Selective.prepare pair.number limits.signed.column Plain.ByteArray.File.policy
      (ColumnIndex.Signed.decodePage limits.signed.scalar pair.numberLayout) group).mapError .number
    let textPlan ← (Selective.prepare pair.text limits.reader.primitive.column.column Plain.ByteArray.File.policy
      (Int32ByteArrayGroup.decodeByteArray limits.reader.primitive.column pair.textLayout) group).mapError .text
    return ⟨⟨pair, predicate, numberPlan, textPlan, ⟨batch, full⟩⟩, rfl⟩

def prepare (limits : Limits) (source : Bytes) (group numberOrdinal textOrdinal : Nat) :
    Except Error (Prepared limits group) := do
  let pair ← Pair.openFile limits.reader source numberOrdinal textOrdinal
  (preparePair limits pair group).map Subtype.val

def Pair.assemble (pair : Pair) (group : Nat) :
    List (Selective.Result Int32) → List (Selective.Result Bytes) → Except Error (List pair.Batch)
  | [], [] => .ok []
  | number :: numbers, text :: texts => do
    let decoded ← (Plain.ByteArray.Utf8.decodeSlots group text.slots).mapError .utf8
    if aligned : decoded.length = number.slots.length then
      let rest ← pair.assemble group numbers texts
      return pair.batch number.slots decoded aligned :: rest
    else throw .alignment
  | _, _ => .error .alignment

abbrev Selection := (schema : Logical.Schema) → Scan.Projection schema

structure Result where
  stream : Logical.Stream Unit
  /-- Actual successful callbacks, in predicate and UTF-8 order per window. -/
  decodedPages : List (List Nat × List Nat)

variable {limits : Limits} {group : Nat}

def Prepared.windows (prepared : Prepared limits group) (comparison : Comparison) (value : Int32) :
    List Window :=
  retainedWindows prepared.predicate comparison value

def Pair.normalize (pair : Pair) (batches : List pair.Batch) : Logical.Stream Unit :=
  Logical.ofParquet (.ok ⟨pair.native.schema, ⟨batches, .eos⟩⟩)

/-- Shared nullable Int32 comparison and ordered projection on the ordinary
mixed reader of the same exact group. -/
def Prepared.reference (prepared : Prepared limits group) (comparison : Comparison)
    (value : Int32) (selection : Selection) : Logical.Stream Unit :=
  Logical.scanInt32 (Logical.ofParquet (.ok ⟨prepared.pair.native.schema,
    prepared.pair.native.traceGroups limits.reader [group]⟩)) ⟨0, comparison, value⟩ selection

/-- A reusable request on the original group and query. The stored charges
    come from the shared checked planner. -/
structure Request (prepared : Prepared limits group) (budget : Selective.Limits)
    (comparison : Comparison) (value : Int32) (selection : Selection) where
  private mk ::
  windows : List Window
  private numberWork : Nat
  private textWork : Nat
  work : Nat
  private retained : windows = prepared.windows comparison value
  windows_le : windows.length ≤ budget.maxWindows
  work_le : work ≤ budget.maxWork

/-- Charge both independent column schedules together before executing
either. Include the second planning pass and the generated row/field work. -/
def Prepared.plan (prepared : Prepared limits group) (budget : Selective.Limits)
    (comparison : Comparison) (value : Int32) (selection : Selection) :
    Except Error (Request prepared budget comparison value selection) := do
  let decisionWork := prepared.numberPlan.pages.length
  if budget.maxWork < decisionWork then return ← throw (.workLimit budget.maxWork decisionWork)
  let windows := prepared.windows comparison value
  if overWindows : budget.maxWindows < windows.length then
    throw (.windowLimit budget.maxWindows windows.length)
  else
    let planning := decisionWork + Selective.planningWork prepared.numberPlan.pages windows +
      Selective.planningWork prepared.textPlan.pages windows
    if budget.maxWork < planning then return ← throw (.workLimit budget.maxWork planning)
    let outputWidth := (selection prepared.pair.logical.schema).width
    if limits.reader.primitive.maxFields < outputWidth then
      throw (.projectionLimit limits.reader.primitive.maxFields outputWidth)
    let numberWork := Selective.queryWork prepared.numberPlan.pages windows
    let textWork := Selective.queryWork prepared.textPlan.pages windows
    let rows := (windows.map Window.length).sum
    let work := planning + numberWork + textWork + rows * (rows + 1) * (2 + outputWidth)
    if overWork : budget.maxWork < work then throw (.workLimit budget.maxWork work)
    else
      return ⟨windows, numberWork, textWork, work, rfl,
        Nat.le_of_not_gt overWindows, Nat.le_of_not_gt overWork⟩

structure Execution (pair : Pair) where
  batches : List pair.Batch
  decodedPages : List (List Nat × List Nat)

/-- Execute the two charged schedules once, before the common logical scan. -/
def Prepared.execute (prepared : Prepared limits group) {budget : Selective.Limits}
    {comparison : Comparison} {value : Int32} {selection : Selection}
    (request : Request prepared budget comparison value selection) :
    Except Error (Execution prepared.pair) := do
  let numbers ← (prepared.numberPlan.read { budget with maxWork := request.numberWork } request.windows).mapError .number
  let texts ← (prepared.textPlan.read { budget with maxWork := request.textWork } request.windows).mapError .text
  let batches ← prepared.pair.assemble group numbers texts
  return ⟨batches, (numbers.map Selective.Result.decodedPages).zip (texts.map Selective.Result.decodedPages)⟩

/-- Execute the two admitted schedules and apply the shared query to the
assembled predicate and payload rows. -/
def Prepared.run (prepared : Prepared limits group) (budget : Selective.Limits)
    (comparison : Comparison) (value : Int32) (selection : Selection) : Except Error Result := do
  let request ← prepared.plan budget comparison value selection
  let result ← prepared.execute request
  return ⟨Logical.scanInt32 (prepared.pair.normalize result.batches) ⟨0, comparison, value⟩ selection,
    result.decodedPages⟩

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query
