module

public import Silmaril.Formats.Sqlite.ResultInterop.Defs
public import Silmaril.Formats.Arrow.MixedFlat.Events.Defs

/-! Materialized SQLite INTEGER and valid UTF-8 TEXT through ordered Scan rows
and the mixed Arrow event carrier. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.MixedFlat.Events (Cell)

/-- Each label carries the exact projected name and nullability. -/
structure Descriptor where
  textFirst : Bool
  integer : String × Bool
  text : String × Bool
  deriving DecidableEq, Repr

def Descriptor.arrange {α : Type*} (descriptor : Descriptor) (first second : α) : α × α :=
  if descriptor.textFirst then (second, first) else (first, second)

def Descriptor.fields (descriptor : Descriptor) : List MixedFlat.Field :=
  let fields := descriptor.arrange
    ⟨descriptor.integer.1, descriptor.integer.2, .primitive .int32⟩
    ⟨descriptor.text.1, descriptor.text.2, .primitive .utf8⟩
  [fields.1, fields.2]

def Descriptor.schema (descriptor : Descriptor) : Scan.Schema MixedFlat.Field Unit :=
  MixedFlat.Events.schema descriptor.fields

abbrev Row (descriptor : Descriptor) := Scan.Row descriptor.schema (fun _ => Cell)
abbrev Table (descriptor : Descriptor) := Scan.Table descriptor.schema (fun _ => Cell)
abbrev Observation := Scan.Observation MixedFlat.Field (fun _ : Unit => Cell)
abbrev Stream (Error : Type) := Events.EventStream MixedFlat.Field (fun _ : Unit => Cell) Error

abbrev Pair := Option Int32 × Option String

def intCell (value : Option Int32) : Option Cell := value.map (Cell.primitive ∘ Arrow.Value.int32)
def textCell (value : Option String) : Option Cell := value.map (Cell.primitive ∘ Arrow.Value.utf8)

def Descriptor.row (descriptor : Descriptor) (pair : Pair) : Row descriptor :=
  let cells := descriptor.arrange (intCell pair.1) (textCell pair.2)
  Fin.cases cells.1 (fun _ => cells.2)

inductive Column where
  | integer | text
  deriving DecidableEq, Repr

inductive RowError where
  | sqlite (cause : ResultInterop.RowError)
  | textEncoding (actual : TextEncoding)
  | invalidUtf8
  | requiredNull (column : Column)
  | arrowCell (column : Column)
  deriving DecidableEq, Repr

inductive Error where
  | row (index : Nat) (cause : RowError)
  deriving DecidableEq, Repr

inductive ObserveError where
  | schemaMismatch
  | rows (cause : Error)
  deriving DecidableEq, Repr

inductive ReadError (SourceError : Type) where
  | openError (cause : SourceError)
  | termination (outcome : Events.Termination SourceError)
  | observation (cause : ObserveError)
  deriving DecidableEq

/-- Accept only TEXT explicitly tagged UTF-8 and validate the complete byte
sequence. Decoding preserves embedded NUL and performs no normalization. -/
def encodeText : SqlValue → Except RowError (Option String)
  | .null => .ok none
  | .text text =>
    if text.encoding ≠ .utf8 then .error (.textEncoding text.encoding)
    else match String.fromUTF8? text.bytes with
      | some decoded => .ok (some decoded)
      | none => .error .invalidUtf8
  | value => .error (.sqlite (.storageClass .text value.storageClass))

def checkNulls (descriptor : Descriptor) (pair : Pair) : Except RowError Unit :=
  if !descriptor.integer.2 && pair.1.isNone then .error (.requiredNull .integer)
  else if !descriptor.text.2 && pair.2.isNone then .error (.requiredNull .text)
  else .ok ()

def encodeRow (descriptor : Descriptor) (row : List SqlValue) : Except RowError Pair :=
  match row with
  | [first, second] => do
    let cells := descriptor.arrange first second
    let integer ← (ResultInterop.encodeInteger cells.1).mapError .sqlite
    let text ← encodeText cells.2
    let pair := (integer, text)
    checkNulls descriptor pair
    return pair
  | _ => .error (.sqlite (.width row.length))

def readIntCell : Option Cell → Except RowError (Option Int32)
  | none => .ok none
  | some (.primitive (.int32 value)) => .ok (some value)
  | _ => .error (.arrowCell .integer)

def readTextCell : Option Cell → Except RowError (Option String)
  | none => .ok none
  | some (.primitive (.utf8 value)) => .ok (some value)
  | _ => .error (.arrowCell .text)

def rowPair (descriptor : Descriptor) (row : Row descriptor) : Except RowError Pair := do
  let cells := descriptor.arrange (row (0 : Fin 2)) (row (1 : Fin 2))
  let integer ← readIntCell cells.1
  let text ← readTextCell cells.2
  return (integer, text)

def sqliteRow (descriptor : Descriptor) (pair : Pair) : List SqlValue :=
  let integer := (pair.1.map (SqlValue.integer ∘ Int32.toInt64)).getD .null
  let text := (pair.2.map (SqlValue.text ∘ Text.utf8)).getD .null
  let values := descriptor.arrange integer text
  [values.1, values.2]

def decodeRow (descriptor : Descriptor) (row : Row descriptor) : Except RowError (List SqlValue) := do
  let pair ← rowPair descriptor row
  checkNulls descriptor pair
  return sqliteRow descriptor pair

def toTable (descriptor : Descriptor) (rows : List (List SqlValue)) : Except Error (Table descriptor) :=
  rows.zipIdx.mapM fun (row, index) =>
    ((encodeRow descriptor row).map descriptor.row).mapError (.row index)

def fromTable (descriptor : Descriptor) (table : Table descriptor) : Except Error (List (List SqlValue)) :=
  table.zipIdx.mapM fun (row, index) => (decodeRow descriptor row).mapError (.row index)

/-- A generic observation must match every position, including the full Arrow
kind, label and required/nullable flag. Cells are then checked in row order. -/
def fromObservation (descriptor : Descriptor) (source : Observation) :
    Except ObserveError (List (List SqlValue)) :=
  if h : Silmaril.Formats.Relational.NamedTable.schemaMatches source.schema descriptor.schema = true then
    let same := (Silmaril.Formats.Relational.NamedTable.schemaMatches_eq_true_iff _ _).mp h
    let rows : Scan.Table descriptor.schema (fun _ => Cell) := same ▸ source.rows
    (fromTable descriptor rows).mapError .rows
  else .error .schemaMismatch

/-- A completed result gives one aligned Arrow batch, even for zero rows. -/
def toArrow (descriptor : Descriptor) (rows : List (List SqlValue)) : Stream Error :=
  (toTable descriptor rows).map fun table => ⟨descriptor.schema, ⟨[AlignedColumns.ofRows table], .eos⟩⟩

/-- Only EOS can produce an observation. Successful import follows batch and
row order and erases the original batch boundaries. -/
def fromArrow {SourceError : Type} (descriptor : Descriptor) (stream : Stream SourceError) :
    Except (ReadError SourceError) (List (List SqlValue)) :=
  match stream.collect with
  | .error error => .error (.openError error)
  | .ok ⟨table, .eos⟩ => (fromObservation descriptor table).mapError .observation
  | .ok ⟨_, outcome⟩ => .error (.termination outcome)

end Silmaril.Formats.Sqlite.ResultInterop.Utf8
