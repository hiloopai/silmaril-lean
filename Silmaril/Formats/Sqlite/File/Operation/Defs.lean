module

public import Silmaril.Formats.Sqlite.File.Defs

/-! # SQLite file operation boundary

This module is a small, executable boundary shared by native SQLite file tools.
It keeps four concerns separate:

* `ByteSnapshot` is the immutable byte input. It contains no I/O action.
* `readOnlyAdmit` parses bytes as a SQLite database file before any rewrite or
  in-place action is considered.
* `Outcome` distinguishes unsupported inputs, diagnosed invalid inputs, and
  ordinary I/O failures. Pure operations do not manufacture I/O failures, but
  file-system wrappers can preserve them without reusing `unsupported` or
  `invalid`.
* `verifyObservation` is a reusable rebuild/publication check: observe the
  source and output snapshots, then require equality of the observations.

The boundary intentionally does not say that a structurally admitted file is
logically correct. Logical agreement belongs to the observation supplied by the
caller. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Operation

open Silmaril.Formats.Sqlite

/-- An immutable byte snapshot, separated from the I/O action that produced it. -/
structure ByteSnapshot where
  bytes : Bytes
  deriving DecidableEq

/-- Ordinary host I/O failures for wrappers around the pure operations. -/
inductive IoFailure where
  | read (path : String)
  | write (path : String)
  | replace (path : String)
  deriving DecidableEq, Repr

/-- Operation result with explicit support, validity and I/O channels. -/
inductive Outcome (α unsupported invalid : Type) where
  | ok (value : α)
  | unsupported (reason : unsupported)
  | invalid (diagnostic : invalid)
  | io (failure : IoFailure)
  deriving DecidableEq, Repr

namespace Outcome

variable {α β unsupported invalid : Type}

/-- Map a successful value, preserving support, validity and I/O outcomes. -/
def map (f : α → β) : Outcome α unsupported invalid → Outcome β unsupported invalid
  | .ok value => .ok (f value)
  | .unsupported reason => .unsupported reason
  | .invalid diagnostic => .invalid diagnostic
  | .io failure => .io failure

/-- Monadic sequencing for operations with the same error channels. -/
def bind (value : Outcome α unsupported invalid) (next : α → Outcome β unsupported invalid) :
    Outcome β unsupported invalid :=
  match value with
  | .ok result => next result
  | .unsupported reason => .unsupported reason
  | .invalid diagnostic => .invalid diagnostic
  | .io failure => .io failure

/-- `true` exactly for successful outcomes. -/
def isOk : Outcome α unsupported invalid → Bool
  | .ok _ => true
  | _ => false

end Outcome

/-- The parsed database file produced by read-only byte admission. -/
structure ReadOnlySnapshot where
  bytes : Bytes
  file : File.DatabaseFile

/-- Diagnosed byte-admission failures. A failure to parse SQLite bytes is not
an unsupported feature request; it is an invalid database image for this file
format boundary. -/
inductive AdmissionInvalid where
  | malformed
  deriving DecidableEq, Repr

/-- Read-only admission from bytes to SQLite's file parser. This accepts both
zero-byte empty databases and initialized images; it performs no schema,
b-tree, row or VACUUM-specific filtering. -/
def readOnlyAdmit (snapshot : ByteSnapshot) : Outcome ReadOnlySnapshot Empty AdmissionInvalid :=
  match File.read? snapshot.bytes with
  | some file => .ok ⟨snapshot.bytes, file⟩
  | none => .invalid .malformed

/-- Convenience entry point for callers that have raw bytes but no named
snapshot value. -/
def readOnlyAdmitBytes (bytes : Bytes) : Outcome ReadOnlySnapshot Empty AdmissionInvalid :=
  readOnlyAdmit ⟨bytes⟩

/-- A pure read-only operation over a byte snapshot. -/
structure ReadOnlyOp (α unsupported invalid : Type) where
  run : ByteSnapshot → Outcome α unsupported invalid

/-- A checked rebuild/publication result. `verified` is the formal statement
that the caller's chosen observation did not change. -/
structure RebuildCertificate (observation : Type) where
  bytes : Bytes
  sourceObservation : observation
  outputObservation : observation
  verified : outputObservation = sourceObservation

/-- A checked rebuild/publication result for a caller-supplied observation
relation. This supports tools such as VACUUM whose output may deliberately
renumber physical roots while preserving a normalized logical observation. -/
structure RebuildRelationCertificate (observation : Type) (related : observation → observation → Prop) where
  bytes : Bytes
  sourceObservation : observation
  outputObservation : observation
  verified : related outputObservation sourceObservation

/-- Verify a rebuild by comparing caller-supplied observations of the source
and output snapshots with a decidable relation. Unsupported, invalid and I/O
outcomes from either observation are preserved in their own channels. A
mismatch is a diagnosed invalid rebuild, supplied by the caller.

Use equality as the relation for ordinary immutable-observation checks. A
VACUUM tool that plans a root-page remap should instead observe a normalized
shape or supply a relation that treats that remap as expected. -/
def verifyObservationBy {observation unsupported invalid : Type}
    (related : observation → observation → Prop) [DecidableRel related]
    (observe : ByteSnapshot → Outcome observation unsupported invalid) (mismatch : invalid)
    (source output : ByteSnapshot) :
    Outcome (RebuildRelationCertificate observation related) unsupported invalid :=
  match observe source with
  | .ok sourceObservation =>
    match observe output with
    | .ok outputObservation =>
      if h : related outputObservation sourceObservation then
        .ok ⟨output.bytes, sourceObservation, outputObservation, h⟩
      else
        .invalid mismatch
    | .unsupported reason => .unsupported reason
    | .invalid diagnostic => .invalid diagnostic
    | .io failure => .io failure
  | .unsupported reason => .unsupported reason
  | .invalid diagnostic => .invalid diagnostic
  | .io failure => .io failure

/-- Verify a rebuild by equality of caller-supplied observations. -/
def verifyObservation {observation unsupported invalid : Type} [DecidableEq observation]
    (observe : ByteSnapshot → Outcome observation unsupported invalid) (mismatch : invalid)
    (source output : ByteSnapshot) : Outcome (RebuildCertificate observation) unsupported invalid :=
  match verifyObservationBy (fun outputObservation sourceObservation =>
      outputObservation = sourceObservation) observe mismatch source output with
  | .ok certificate =>
    .ok ⟨certificate.bytes, certificate.sourceObservation, certificate.outputObservation,
      certificate.verified⟩
  | .unsupported reason => .unsupported reason
  | .invalid diagnostic => .invalid diagnostic
  | .io failure => .io failure

end Silmaril.Formats.Sqlite.File.Operation
