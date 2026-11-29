module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Defs
public import Silmaril.Formats.Arrow.Events.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Thms

/-! Positional recursive Arrow Events for checked V5 streams. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events

@[expose] public section

open Silmaril.Relational

abbrev TypedValue {K V : Type} (fits : Field K → Option V → Prop) (field : Field K) :=
  {value : V // fits field (some value)}

abbrev ValueFor {K : Type} [FieldKind K] (field : Field K) :=
  {value : Batch.Rows.Value // Batch.Rows.CellFits field (some value)}
abbrev Value := ValueFor (K := Wire.Kind)
abbrev Signature (K : Type := Wire.Kind) := Scan.Schema (Option String) (Field K)
abbrev EventStreamFor (K : Type) [FieldKind K] :=
  Arrow.Events.EventStream (Option String) (ValueFor (K := K)) Stream.Error
abbrev EventStream := EventStreamFor Wire.Kind
abbrev BatchEvent {K : Type} [FieldKind K] (signature : Signature K) := Arrow.Events.Batch signature ValueFor
abbrev Trace {K : Type} [FieldKind K] (signature : Signature K) := Arrow.Events.Trace signature ValueFor Stream.Error

def fieldName {K : Type} : Field K → Option String
  | .node name _ _ _ => name

/-- Each original declaration occupies its own position, including absent,
empty and repeated names. The full recursive declaration is the type index. -/
def signature {K : Type} (fields : List (Field K)) : Signature K :=
  let fields := fields.toArray
  ⟨fields.size, fun i => let field := fields[i]; (fieldName field, field)⟩

def declarations {K : Type} (source : Signature K) : List (Option String × Field K) :=
  List.ofFn source.kind

def cell {K : Type} [FieldKind K] (field : Field K) : (raw : Batch.Rows.Cell) →
    Batch.Rows.CellFits field raw → Option (ValueFor field)
  | none, _ => none
  | some present, checked => some ⟨present, checked⟩

def typedCell {K V : Type} {fits : Field K → Option V → Prop} (field : Field K) :
    (raw : Option V) → fits field raw → Option (TypedValue fits field)
  | none, _ => none
  | some present, checked => some ⟨present, checked⟩

def typedRow {K V : Type} {fits : Field K → Option V → Prop} (fields : List (Field K))
    (row : List (Option V)) (length : row.length = fields.length)
    (fitsAt : ∀ {i : Nat} (fieldBound : i < fields.length) (cellBound : i < row.length),
      fits fields[i] row[i]) : Scan.Row (signature fields) (TypedValue fits) :=
  let cells := row.toArray
  fun i =>
    have aligned : i.val < fields.length := by simpa [signature] using i.isLt
    have bound : i.val < row.length := by rwa [length]
    let raw := cells[i.val]'(by simpa [cells] using bound)
    typedCell ((signature fields).kind i).2 raw
      (by simpa [signature, raw, cells] using fitsAt aligned bound)

def untypeRow {K V : Type} {fits : Field K → Option V → Prop} {source : Signature K}
    (row : Scan.Row source (TypedValue fits)) : List (Option V) :=
  List.ofFn fun i => (row i).map Subtype.val

def ofBatchWith {K V : Type} {fits : Field K → Option V → Prop}
    (fields : List (Field K)) (batch : Batch.Rows.Observation V)
    (typed : ∀ row ∈ batch.rows, List.Forall₂ fits fields row) :
    Arrow.Events.Batch (signature fields) (TypedValue fits) :=
  AlignedColumns.ofRows (batch.rows.attach.map fun row =>
    let checked := typed row.val row.property
    typedRow fields row.val checked.length_eq.symm (fun left right => checked.get left right))

def eraseBatchWith {K V : Type} {source : Signature K} {fits : Field K → Option V → Prop}
    (event : Arrow.Events.Batch source (TypedValue fits)) : Batch.Rows.Observation V :=
  ⟨event.rowCount, event.toRows.map untypeRow⟩

def ofRow {K : Type} [FieldKind K] (fields : List (Field K)) (row : Batch.Rows.Row)
    (fits : Batch.Rows.RowFits fields row) :
    Scan.Row (signature fields) ValueFor :=
  typedRow fields row (by exact fits.length) (by intro _ fieldBound cellBound; exact fits.cell_at fieldBound cellBound)

def eraseRow {K : Type} [FieldKind K] {source : Signature K} (row : Scan.Row source ValueFor) : Batch.Rows.Row :=
  untypeRow row

def rowsOfBatch {K : Type} [FieldKind K] (fields : List (Field K)) (batch : Batch.Rows.Observation)
    (fits : ∀ row ∈ batch.rows, Batch.Rows.RowFits fields row) :
    Scan.Table (signature fields) ValueFor :=
  batch.rows.attach.map fun row => ofRow fields row.val (fits _ row.property)

/-- Use the shared transposition, which preserves the row count at width zero. -/
def ofBatch {K : Type} [FieldKind K] (fields : List (Field K)) (batch : Batch.Rows.Observation)
    (fits : ∀ row ∈ batch.rows, Batch.Rows.RowFits fields row) : BatchEvent (signature fields) :=
  AlignedColumns.ofRows (rowsOfBatch fields batch fits)

def eraseBatch {K : Type} [FieldKind K] {source : Signature K} (event : BatchEvent source) : Batch.Rows.Observation :=
  ⟨event.rowCount, event.toRows.map eraseRow⟩

def terminal {E : Type} : Stream.End E → Arrow.Events.Termination (Stream.Error E)
  | .eos .. => .eos
  | .failed ordinal offset cause => .readError (.failed ordinal offset cause)

def ofTrace {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} (trace : Stream.Trace K)
    (wire : Stream.TraceWire limits input trace) : Trace (signature trace.schema.fields) :=
  ⟨trace.batches.attach.map (fun record =>
    ofBatch trace.schema.fields record.val.observed (by
      exact (Formats.Arrow.RecursiveSchema.Stream.RecordWire.rows (wire.chain.record_of_mem record.property)).2)),
    terminal trace.terminal⟩

/-- Open and decode once. The original schema error stays outside the
event trace, and only the reached terminal failure becomes a read error. -/
def readFor (K : Type) [IpcKind K] (limits : Batch.Limits) (input : KBytes) : EventStreamFor K :=
  match original : Stream.readTraceFor K limits input with
  | .error cause => .error (.schema cause)
  | .ok trace =>
    .ok ⟨signature trace.schema.fields, ofTrace (limits := limits) (input := input) trace (by exact RecursiveSchema.Stream.readTraceFor_wire original)⟩

def read (limits : Batch.Limits) (input : KBytes) : EventStream :=
  readFor Wire.Kind limits input

/-- Logical positional projection of validated recursive events, with
the original error type and terminal outcome. -/
def projectTrace {K : Type} {V : Field K → Type} {source : Signature K} {Failure : Type}
    (projection : Scan.Projection source)
    (trace : Arrow.Events.Trace source V Failure) :
    Arrow.Events.Trace projection.schema V Failure :=
  ⟨trace.batches.map projection.projectColumns, trace.termination⟩

def project {K Failure : Type} {V : Field K → Type}
    (stream : Arrow.Events.EventStream (Option String) V Failure)
    (projection : (source : Signature K) → Scan.Projection source) :
    Arrow.Events.EventStream (Option String) V Failure :=
  stream.map fun ⟨source, trace⟩ => ⟨(projection source).schema, projectTrace (projection source) trace⟩

def projectCells {K V : Type} {source : Signature K}
    (selection : Scan.Projection source) (row : List (Option V)) : List (Option V) :=
  List.ofFn fun i => row[(selection.index i).val]?.getD none

def projectObservation {K V : Type} {source : Signature K}
    (selection : Scan.Projection source) (batch : Batch.Rows.Observation V) :
    Batch.Rows.Observation V :=
  ⟨batch.rowCount, batch.rows.map (projectCells selection)⟩

def readProjectedFor (K : Type) [IpcKind K] (limits : Batch.Limits) (input : KBytes)
    (projection : (source : Signature K) → Scan.Projection source) : EventStreamFor K :=
  project (readFor K limits input) projection

def readProjected (limits : Batch.Limits) (input : KBytes)
    (projection : (source : Signature) → Scan.Projection source) : EventStream :=
  readProjectedFor Wire.Kind limits input projection

/-- The shared event result preserves every original schema position,
complete logical batch and reached terminal outcome. -/
structure StreamWire {K : Type} [IpcKind K] (limits : Batch.Limits) (input : KBytes) (source : Signature K)
    (events : Trace source) : Prop where
  trace : ∃ original,
    Stream.readTraceFor K limits input = .ok original ∧
    Stream.TraceWire limits input original ∧
    declarations source = original.schema.fields.map (fun field => (fieldName field, field)) ∧
    events.batches.map eraseBatch = original.batches.map Stream.Completed.observed ∧
    events.termination = terminal original.terminal

end

end Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events
