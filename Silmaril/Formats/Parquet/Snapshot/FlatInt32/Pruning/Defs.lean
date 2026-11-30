module

public import Silmaril.Formats.Parquet.Footer.Statistics.Int32.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Defs

/-! Full Arrow queries over an immutable flat INT32 Parquet snapshot. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning

open Silmaril.Relational Silmaril.Formats.Arrow
open Footer.Statistics.Int32 (Bounds)

inductive Comparison where
  | eq | lt | gt
  deriving DecidableEq, Repr

/-- One comparison on the full input row, addressed by its physical ordinal. -/
structure Query where
  column : Nat
  comparison : Comparison
  value : Int32

def Comparison.test (comparison : Comparison) (cell value : Int32) : Bool :=
  match comparison with
  | .eq => decide (cell.toInt = value.toInt)
  | .lt => decide (cell.toInt < value.toInt)
  | .gt => decide (value.toInt < cell.toInt)

/-- Null comparisons are unknown, as is an out-of-range column. Existing
relational scan semantics keep only true rows and project after filtering. -/
def Query.predicate (query : Query) (schema : Scan.Schema String Unit) :
    Scan.Predicate schema Cell := fun row =>
  if valid : query.column < schema.width then
    (row ⟨query.column, valid⟩).map (query.comparison.test · query.value)
  else none

def Query.excludes (query : Query) (bounds : Bounds) : Bool :=
  match query.comparison with
  | .eq => decide (query.value.toInt < bounds.lower.toInt ∨ bounds.upper.toInt < query.value.toInt)
  | .lt => decide (query.value.toInt ≤ bounds.lower.toInt)
  | .gt => decide (bounds.upper.toInt ≤ query.value.toInt)

/-- Missing, ineligible and malformed statistics all yield keep. -/
def Query.keep (query : Query) (bounds : Array (Option Bounds)) (index : Nat) : Bool :=
  match bounds[index]? with
  | some (some bound) => !query.excludes bound
  | _ => true

variable {schema : Scan.Schema String Unit} {Failure : Type}

/-- The bound contains every present value at the query position. No property
of null cells or of the exact extremal values is needed. -/
def Query.Covers (query : Query) (bounds : Bounds) (rows : Scan.Table schema Cell) : Prop :=
  ∀ row ∈ rows, ∀ i : Fin schema.width, i.val = query.column →
    ∀ value, row i = some value → bounds.Contains value

/-- A source supporting the skipped reads would decode them successfully, and
their statistics bound the decoded query column. The parser alone cannot
establish either property. Successful decoding is required because the full
Arrow observation includes read failures. -/
def Query.Sound (query : Query) (bounds : Array (Option Bounds))
    (source : Reader.Source Nat schema Cell Failure) : Prop :=
  ∀ index ∈ source.groups, ∀ bound, bounds[index]? = some (some bound) → query.excludes bound = true →
    ∃ rows, source.readGroup index = .ok rows ∧ query.Covers bound rows

def Query.bounds (query : Query) (limits : Limits) (snapshot : Snapshot.Checked) :
    Array (Option Bounds) :=
  Footer.Statistics.Int32.read limits.snapshot.footer snapshot query.column

/-- The skipped-read contract for the exact bytes, schema, and reader limits. -/
def Query.InputSound (query : Query) (limits : Limits) (schema : Scan.Schema String Unit)
    (bytes : Bytes) : Prop :=
  ∀ snapshot decode, Snapshot.check (Failure := Error Unit) limits.snapshot bytes = .ok snapshot →
    bind (InputFailure := Unit) limits schema snapshot.metadata = .ok decode →
    query.Sound (query.bounds limits snapshot) (snapshot.source decode)

/-- Filter original footer ordinals before page decoding. Every retained
group uses the original decoder and row count check. Consume this source
with the query predicate and the skipped-read contract in `Query.Sound`. -/
def Query.pruneSource (query : Query) (limits : Limits) (snapshot : Snapshot.Checked)
    (decode : Snapshot.DecodeGroup schema Cell Failure) :
    Reader.Source Nat schema Cell (Snapshot.Error Failure) :=
  let source := snapshot.source decode
  let bounds := query.bounds limits snapshot
  { source with groups := source.groups.filter (query.keep bounds) }

/-- Execute against a source with sound skipped reads (see `Query.Sound`). -/
def Query.scanPruned (query : Query) (limits : Limits) (snapshot : Snapshot.Checked)
    (decode : Snapshot.DecodeGroup schema Cell Failure)
    (projection : (s : Scan.Schema String Unit) → Scan.Projection s) :
    Events.EventStream String Cell (Snapshot.Error Failure) :=
  (Reader.readAll (.ok ⟨schema, query.pruneSource limits snapshot decode⟩)).scan
    projection query.predicate

/-- Open flat PLAIN INT32 bytes and run the opt-in query on input satisfying
`Query.InputSound`. -/
def Query.readAllPruned (query : Query) (limits : Limits) (schema : Scan.Schema String Unit)
    (bytes : Bytes) (projection : (s : Scan.Schema String Unit) → Scan.Projection s) :
    Events.EventStream String Cell (Snapshot.Error (Error Unit)) :=
  match Snapshot.check limits.snapshot bytes with
  | .error error => .error error
  | .ok snapshot =>
    match bind limits schema snapshot.metadata with
    | .error error => .error (.schema error)
    | .ok decode => query.scanPruned limits snapshot decode projection

end Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning
