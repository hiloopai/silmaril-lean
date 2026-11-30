module

public import Silmaril.Semantics.SQLite.Relational.Value.Defs
public import Silmaril.Formats.Relational.NamedTable.MixedIpc.Export.Defs
public import Silmaril.Formats.Relational.NamedTable.Thms

/-!
# Ordered SQLite results at the Int32/BinaryView table boundary

The caller supplies the projected labels, column order and nullability. The input
is already observed SQLite storage values, with one list per row in result order.
Admission checks actual storage classes, without applying SQLite affinity.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.ResultInterop

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats.Arrow
open Silmaril.Formats.Relational
open Silmaril.Formats.Relational.NamedTable.MixedIpc

inductive RowError where
  | width (actual : Nat)
  | storageClass (expected actual : StorageClass)
  | integerOutOfRange (value : Int64)
  | requiredNull (kind : Kind)
  deriving DecidableEq, Repr

inductive Error where
  | row (index : Nat) (cause : RowError)
  deriving DecidableEq, Repr

inductive ReadError (SourceError : Type) where
  | openError (error : SourceError)
  | termination (outcome : Events.Termination SourceError)
  | schemaMismatch
  | rows (error : Error)
  deriving DecidableEq

def encodeInteger : SqlValue → Except RowError (Option Int32)
  | .null => .ok none
  | .integer x =>
    let narrowed := x.toInt32
    if narrowed.toInt64 = x then .ok (some narrowed) else .error (.integerOutOfRange x)
  | value => .error (.storageClass .integer value.storageClass)

def encodeBlob : SqlValue → Except RowError (Option (List UInt8))
  | .null => .ok none
  | .blob bytes => .ok (some bytes.data.toList)
  | value => .error (.storageClass .blob value.storageClass)

/-- The generic row carrier permits nulls at every position. Enforce the
descriptor's field constraints at both conversion boundaries. -/
def checkNulls (descriptor : Descriptor) (pair : Pair) : Except RowError Unit :=
  if !descriptor.integer.2 && pair.1.isNone then .error (.requiredNull .int32)
  else if !descriptor.binary.2 && pair.2.isNone then .error (.requiredNull .binaryView)
  else .ok ()

def encodeRow (descriptor : Descriptor) (row : List SqlValue) : Except RowError Pair :=
  match row with
  | [first, second] => do
    let (integer, blob) := if descriptor.viewFirst then (second, first) else (first, second)
    let intSlot ← encodeInteger integer
    let blobSlot ← encodeBlob blob
    let pair := (intSlot, blobSlot)
    checkNulls descriptor pair
    return pair
  | _ => .error (.width row.length)

/-- Recover storage values in the order of the projected fields. -/
def decodeRow (descriptor : Descriptor) (pair : Pair) : List SqlValue :=
  let integer := (pair.1.map (SqlValue.integer ∘ Int32.toInt64)).getD .null
  let blob := (pair.2.map (SqlValue.blob ∘ List.toByteArray)).getD .null
  if descriptor.viewFirst then [blob, integer] else [integer, blob]

def toTable (descriptor : Descriptor) (rows : List (List SqlValue)) :
    Except Error (Scan.Table descriptor.schema Cell) :=
  rows.zipIdx.mapM fun (row, i) =>
    ((encodeRow descriptor row).map descriptor.row).mapError (.row i)

def fromTable (descriptor : Descriptor) (rows : Scan.Table descriptor.schema Cell) :
    Except Error (List (List SqlValue)) :=
  rows.zipIdx.mapM fun (row, i) => do
    let pair := Export.rowPair descriptor row
    (checkNulls descriptor pair).mapError (.row i)
    return decodeRow descriptor pair

/-- Export a completed result as one abstract Arrow batch, even for zero rows. -/
def toArrow (descriptor : Descriptor) (rows : List (List SqlValue)) :
    Events.EventStream Label Cell Error :=
  (toTable descriptor rows).map fun table => ⟨descriptor.schema, ⟨[AlignedColumns.ofRows table], .eos⟩⟩

/-- Only an exact schema and EOS admit a completed result. Batch boundaries
are ignored, and a read or close failure cannot become a partial success. -/
def fromArrow {SourceError : Type} (descriptor : Descriptor)
    (stream : Events.EventStream Label Cell SourceError) :
    Except (ReadError SourceError) (List (List SqlValue)) :=
  match stream.collect with
  | .error error => .error (.openError error)
  | .ok ⟨table, .eos⟩ =>
    if h : NamedTable.schemaMatches table.schema descriptor.schema = true then
      let same := (NamedTable.schemaMatches_eq_true_iff _ _).mp h
      (fromTable descriptor (same ▸ table.rows)).mapError .rows
    else .error .schemaMismatch
  | .ok ⟨_, outcome⟩ => .error (.termination outcome)

end Silmaril.Formats.Sqlite.ResultInterop
