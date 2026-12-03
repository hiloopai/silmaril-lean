module

public import Silmaril.Prelude.Bytes.Defs

/-! Feather V1 is a separate legacy dialect.

The V1 relation is deliberately kept distinct from the Arrow IPC V5 relation.
Its legacy FlatBuffers IDL and reference artifacts still need to be pinned and
implemented before a positive whole-file judgment is exposed. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V1

structure AbstractTable where
  fields : List String
  rows : List (List (Option (List UInt8)))
  deriving DecidableEq, Repr

structure LegacyEvidence where
  idlRevision : String
  referenceRevision : String
  fixtureSha256 : String
  deriving DecidableEq, Repr

/-- A V1 candidate carries the evidence needed to identify the legacy dialect.
The byte-level V1 judgment remains open until those pinned artifacts are
checked against the legacy IDL. -/
structure Candidate where
  input : KBytes
  table : AbstractTable
  evidence : LegacyEvidence

def emptyProfile (_input : KBytes) (_table : AbstractTable) : Prop := False

end Silmaril.Formats.Feather.V1
