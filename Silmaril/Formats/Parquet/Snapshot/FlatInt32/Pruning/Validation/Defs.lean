module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Defs

/-! Executable admission for reusable row-group pruning on one immutable snapshot. -/

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation

open Silmaril.Relational Silmaril.Formats.Arrow
open Footer.Statistics.Int32 (Bounds)

structure Limits where
  reader : FlatInt32.Limits := {}
  maxSnapshotBytes : Nat := 128 * 1024 * 1024
  maxGroups : Nat := 1024

abbrev ReadError := Snapshot.Error (FlatInt32.Error Unit)

inductive Error where
  | snapshotByteLimit (maximum actual : Nat)
  | groupLimit (maximum actual : Nat)
  | reader (cause : ReadError)
  | boundsViolation (index : Nat) (bounds : Bounds)
  deriving DecidableEq, Repr

variable {schema : Scan.Schema String Unit}

private def contains (bounds : Bounds) (value : Int32) : Bool :=
  letI : Decidable (bounds.Contains value) := by unfold Bounds.Contains; infer_instance
  decide (bounds.Contains value)

private def checkGroup (source : Reader.Source Nat schema Cell ReadError)
    (column : Fin schema.width) (bounds : Array (Option Bounds)) (index : Nat) : Except Error Unit := do
  if let some (some bound) := bounds[index]? then
    let rows ← (source.readGroup index).mapError .reader
    unless rows.all (fun row => (row column).all (contains bound)) do
      throw (.boundsViolation index bound)

private def checkGroups (source : Reader.Source Nat schema Cell ReadError)
    (column : Fin schema.width) (bounds : Array (Option Bounds)) : Except Error Unit :=
  source.groups.forM (checkGroup source column bounds)

/-- A checked snapshot, its original decoder and cached footer bounds for one
column. The inputs are type indices, and the constructor is private. -/
structure Checked (limits : Limits) (schema : Scan.Schema String Unit) (bytes : Bytes)
    (column : Fin schema.width) where
  private mk ::
  private snapshot : Snapshot.Checked
  private decode : Snapshot.DecodeGroup schema Cell (FlatInt32.Error Unit)
  private bounds : Array (Option Bounds)
  private bytesAdmitted : bytes.length ≤ limits.maxSnapshotBytes
  private groupsAdmitted : snapshot.groupCount ≤ limits.maxGroups
  private opened : Snapshot.check (Failure := FlatInt32.Error Unit) limits.reader.snapshot bytes =
    .ok snapshot
  private bound : FlatInt32.bind limits.reader schema snapshot.metadata = .ok decode
  private readBounds : Footer.Statistics.Int32.read limits.reader.snapshot.footer snapshot column.val =
    bounds
  private verified : checkGroups (snapshot.source decode) column bounds = .ok ()

/-- Check every original ordinal with usable bounds, using the full row-group
decoder and checking all present values in the selected column. A group without
usable bounds is kept by future scans, including if its pages fail to decode. -/
def validate (limits : Limits) (schema : Scan.Schema String Unit) (bytes : Bytes)
    (column : Fin schema.width) : Except Error (Checked limits schema bytes column) := do
  if bytesAdmitted : bytes.length ≤ limits.maxSnapshotBytes then
    match opened : Snapshot.check limits.reader.snapshot bytes with
    | .error cause => throw (.reader cause)
    | .ok snapshot =>
      if groupsAdmitted : snapshot.groupCount ≤ limits.maxGroups then
        match bound : FlatInt32.bind limits.reader schema snapshot.metadata with
        | .error cause => throw (.reader (.schema cause))
        | .ok decode =>
          let bounds := Footer.Statistics.Int32.read limits.reader.snapshot.footer snapshot column.val
          match verified : checkGroups (snapshot.source decode) column bounds with
          | .error cause => throw cause
          | .ok () =>
            return ⟨snapshot, decode, bounds, bytesAdmitted, groupsAdmitted, opened, bound, rfl, verified⟩
      else
        throw (.groupLimit limits.maxGroups snapshot.groupCount)
  else
    throw (.snapshotByteLimit limits.maxSnapshotBytes bytes.length)

variable {limits : Limits} {bytes : Bytes} {column : Fin schema.width}

/-- Check successful full-reader exhaustion. Groups with usable bounds
already passed the ordinal decoder during admission. Decode the other
groups under the same limits, discarding their rows. -/
def Checked.checkEOF (checked : Checked limits schema bytes column) : Bool :=
  let source := checked.snapshot.source checked.decode
  source.groups.all fun index =>
    match checked.bounds[index]? with
    | some (some _) => true
    | _ =>
      match source.readGroup index with
      | .ok _ => true
      | .error _ => false

/-- Original ordinal decoder restricted by the checked bounds for this
comparison. Apply the same comparison to the returned rows. -/
def Checked.prunedSource (checked : Checked limits schema bytes column)
    (comparison : Comparison) (value : Int32) : Reader.Source Nat schema Cell ReadError :=
  let query : Query := ⟨column.val, comparison, value⟩
  let source := checked.snapshot.source checked.decode
  { source with groups := source.groups.filter (query.keep checked.bounds) }

/-- Reuse the admitted source for another comparison and projection. The scan
filters original ordinals using the cached bounds before decoding retained groups. -/
def Checked.scan (checked : Checked limits schema bytes column)
    (comparison : Comparison) (value : Int32)
    (projection : (s : Scan.Schema String Unit) → Scan.Projection s) :
    Events.EventStream String Cell ReadError :=
  let query : Query := ⟨column.val, comparison, value⟩
  (Reader.readAll (.ok ⟨schema, checked.prunedSource comparison value⟩)).scan projection query.predicate

end Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation
