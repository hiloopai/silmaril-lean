module

public import Silmaril.Formats.Sqlite.File.Defs

/-! # VACUUM byte-level admission surface

Shared data types and small checked helpers for the executable SQLite VACUUM
slice. This is the byte/file boundary: later modules interpret admitted pages,
plan a compact rebuild, and publish bytes from the CLI.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats

inductive Error where
  | malformed
  | unsupported (reason : String)
  | pageFull (page : Nat)
  | verification
  deriving DecidableEq, Repr

structure SchemaRow where
  rowid : Int64
  type : String
  name : String
  tableName : String
  rootPage : Nat
  sql : String
  payload : Bytes
  deriving DecidableEq

structure TableCell where
  rowid : Int64
  sourcePage : Nat
  overflowPages : List Nat
  payload : Bytes
  values : List Value
  deriving DecidableEq

structure Table where
  sourceRoot : Nat
  sourcePages : List Nat
  cells : List TableCell
  deriving DecidableEq

structure Supported where
  image : File.Image
  headerPrefix : Bytes
  schemaRows : List SchemaRow
  schemaPages : List Nat
  tables : List Table

structure TableObservation where
  rootPage : Nat
  rows : List (Int64 × List Value)
  deriving DecidableEq

structure Observation where
  schema : List (Int64 × String × String × String × Nat × String)
  tables : List TableObservation
  deriving DecidableEq

namespace Error

def message : Error → String
  | .malformed => "malformed or unsupported SQLite database image"
  | .unsupported reason => s!"unsupported SQLite VACUUM slice: {reason}"
  | .pageFull page => s!"rebuilt page {page} does not fit"
  | .verification => "internal verification failed: rebuilt image changed the supported observation"

end Error

def fromOption {α : Type} (error : Error) : Option α → Except Error α
  | some value => .ok value
  | none => .error error

def require (condition : Bool) (error : Error) : Except Error Unit :=
  if condition then .ok () else .error error

def be (width value : Nat) : List UInt8 :=
  (List.range width).map fun index => UInt8.ofNat (value / 256 ^ (width - 1 - index))

def writeAt (offset width value : Nat) (bytes : List UInt8) : List UInt8 :=
  bytes.take offset ++ be width value ++ bytes.drop (offset + width)

def compactRoot (index : Nat) : Nat := index + 2

end Silmaril.Formats.Sqlite.Vacuum
