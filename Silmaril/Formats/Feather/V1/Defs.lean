module

public import Silmaril.Prelude.Bytes.Defs

/-! Feather V1 is a separate legacy dialect.

This first V1 profile covers ordered, null-free PLAIN primitive arrays. It
records the legacy CTable/Column/PrimitiveArray metadata and exact data spans.
The FlatBuffers metadata decoder and dictionary/null-bearing extensions remain
open follow-up profiles. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V1

structure AbstractTable where
  fields : List String
  rows : List (List (Option (List UInt8)))
  deriving DecidableEq, Repr

inductive ValueType where
  | int32
  | utf8
  deriving DecidableEq, Repr

inductive Encoding where
  | plain
  | dictionary
  deriving DecidableEq, Repr

/- These fields are the corresponding CTable/Column/PrimitiveArray fields in
   the pinned legacy Feather IDL. `offset` is the absolute file offset used
   by the reference writer. -/
structure PrimitiveArray where
  type : ValueType
  encoding : Encoding
  offset : Nat
  length : Nat
  nullCount : Nat
  totalBytes : Nat
  deriving DecidableEq, Repr

structure Column where
  name : String
  values : PrimitiveArray
  userMetadata : String
  deriving DecidableEq, Repr

structure Table where
  description : String
  numRows : Nat
  columns : List Column
  version : Nat
  metadata : String
  deriving DecidableEq, Repr

def magic : Nat := 0x31414546

def AbstractTable.rowWidth (table : AbstractTable) : Prop :=
  ∀ row ∈ table.rows, row.length = table.fields.length

instance (table : AbstractTable) : Decidable table.rowWidth := by
  unfold AbstractTable.rowWidth
  infer_instance

def PlainArrayWire (input : KBytes) (array : PrimitiveArray)
    (values : List (Option (List UInt8))) : Prop :=
  array.encoding = .plain ∧ array.nullCount = 0 ∧
    values.length = array.length ∧ values.all Option.isSome = true ∧
    array.offset + array.totalBytes ≤ input.len ∧
    (input.toList.drop array.offset).take array.totalBytes =
      (values.map (·.getD [])).flatten

instance (input : KBytes) (array : PrimitiveArray)
    (values : List (Option (List UInt8))) : Decidable (PlainArrayWire input array values) := by
  unfold PlainArrayWire
  infer_instance

structure WholeWire (input : KBytes) (table : AbstractTable) where
  metadata : Table
  metadataStart : Nat
  metadataLength : Nat
  metadataBounds : metadataStart + metadataLength + 8 = input.len
  metadataLengthWord : input.read (input.len - 8) 4 = metadataLength
  header : input.read 0 4 = magic
  footer : input.read (input.len - 4) 4 = magic
  version : metadata.version = 1
  rows : metadata.numRows = table.rows.length
  fields : metadata.columns.map Column.name = table.fields
  shape : table.rowWidth
  arrays : List (Column × List (Option (List UInt8)))
  arrayCount : arrays.length = metadata.columns.length
  arraysMatch : arrays.map (fun item => item.1.name) = metadata.columns.map Column.name
  arraysValid : ∀ item ∈ arrays, PlainArrayWire input item.1.values item.2

def Rel (input : KBytes) (table : AbstractTable) : Prop :=
  Nonempty (WholeWire input table)

structure LegacyEvidence where
  idlRevision : String
  referenceRevision : String
  fixtureSha256 : String
  deriving DecidableEq, Repr

/- A V1 candidate carries the evidence needed to identify the legacy dialect
   while the pinned legacy implementation references are assembled. -/
structure Candidate where
  input : KBytes
  table : AbstractTable
  evidence : LegacyEvidence

theorem Rel.intro {input : KBytes} {table : AbstractTable}
    (wire : WholeWire input table) : Rel input table :=
  ⟨wire⟩

end Silmaril.Formats.Feather.V1
