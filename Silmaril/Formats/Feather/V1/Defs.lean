module

public import Silmaril.Prelude.Bytes.Defs

/-! Feather V1 is a separate legacy dialect.

This first V1 slice records only bounded FEA1 framing and the legacy CTable,
Column, and PrimitiveArray metadata AST. It does not relate an AST to the
metadata bytes. Primitive array decoding and table validity are follow-up
profiles. -/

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

/- Arrow 0.16's legacy FEA1 writer emits CTable.version = 2. This is a
   metadata version and does not identify the IPC Feather V2 container. -/
def metadataVersion : Nat := 2

def magic : Nat := 0x31414546

structure MetadataAst where
  table : Table
  deriving DecidableEq, Repr

/- The bounded carrier for this structural judgment includes the exact
   metadata window selected by the trailer. No parser is applied to it. -/
structure LegacyFraming (input : KBytes) where
  metadataStart : Nat
  metadataLength : Nat
  metadataBytes : KBytes
  minimumSize : 17 ≤ input.len
  inputWf : input.wf = true
  metadataPositive : 0 < metadataLength
  metadataStartBound : 8 ≤ metadataStart
  metadataBounds : metadataStart + metadataLength + 8 = input.len
  metadataDisjoint : metadataStart + metadataLength ≤ input.len - 8
  metadataWf : metadataBytes.wf = true
  metadataExact : metadataBytes.toList =
    (input.toList.drop metadataStart).take metadataLength
  metadataLengthWord : input.read (input.len - 8) 4 = metadataLength
  header : input.read 0 4 = magic
  footer : input.read (input.len - 4) 4 = magic

def framing (input : KBytes) : Prop := Nonempty (LegacyFraming input)

structure LegacyEvidence where
  idlRevision : String
  referenceRevision : String
  fixtureSha256 : String
  deriving DecidableEq, Repr

/- A V1 candidate carries provenance while the metadata parser and table
   relation are assembled. -/
structure Candidate where
  input : KBytes
  table : AbstractTable
  evidence : LegacyEvidence

end Silmaril.Formats.Feather.V1
