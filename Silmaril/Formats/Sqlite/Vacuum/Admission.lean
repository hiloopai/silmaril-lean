module

public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs

/-! # VACUUM byte-level admission surface

Shared data types and small checked helpers for the executable SQLite VACUUM
slice. This is the byte/file boundary: later modules interpret admitted pages,
plan a compact rebuild, and publish bytes from the CLI.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats

inductive Error where
  | invalidOwnership (diagnostics : List Integrity.Ownership.Diagnostic)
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
  sql : Option String
  payload : Bytes
  deriving DecidableEq

abbrev Rows := List (Int64 × Bytes)

/-- Rows retain all on-disk slots, including short records after ALTER and
text that cannot be decoded losslessly as a Lean String. -/
inductive Contents where
  | table (rows : Rows)
  | index (records : List Bytes)
  deriving DecidableEq

structure Tree where
  contents : Contents
  claim : Integrity.Ownership.TreeClaim
  chains : List Integrity.Ownership.ChainClaim

structure Object where
  schema : SchemaRow
  tree? : Option Tree

structure Supported where
  image : File.Image
  headerPrefix : Bytes
  objects : List Object

structure CatalogEntry where
  rowid : Int64
  kind : String
  name : String
  tableName : String
  sql : Option String
  contents? : Option Contents
  deriving DecidableEq

structure Observation where
  encoding : File.TextEncoding
  userVersion : Nat
  applicationId : Nat
  cacheSize : Int
  objects : List CatalogEntry
  deriving DecidableEq

/-- Pair contents with the catalog row that selected them. Physical root
addresses may change. A missing tree is distinct from an empty tree. -/
def Supported.observation (db : Supported) : Observation :=
  let h := db.image.header
  { encoding := h.encoding, userVersion := h.userVersion
    applicationId := h.applicationId, cacheSize := h.cacheSize
    objects := db.objects.map fun obj =>
      let row := obj.schema
      ⟨row.rowid, row.type, row.name, row.tableName, row.sql, obj.tree?.map Tree.contents⟩ }

namespace Error

def message : Error → String
  | .invalidOwnership ds => s!"invalid page ownership: {reprStr ds}"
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

end Silmaril.Formats.Sqlite.Vacuum
