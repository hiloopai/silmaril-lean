module

public import Silmaril.Formats.Sqlite.File.Operation.Defs
public import Silmaril.Formats.Sqlite.Integrity.Integrated.Thms

/-! # Operation bridge for integrated integrity and VACUUM verification

This bridge gives both file-tool owners the same concrete read-only instance:
`admit` walks a byte snapshot into the existing integrated extraction,
`report` exposes the existing quick/full integrity verdicts through the shared
operation `Outcome`, and `observe` turns the same extraction into a logical
observation suitable for VACUUM rebuild verification.

The observation is intentionally weaker than byte equality and separate from
structural validation. It records interpreted schema rows and table rows read
from the extraction. A VACUUM tool may use `verifyRebuild` after it produces
candidate bytes; an integrity tool may use `report` without importing a VACUUM
implementation.

This is the multi-page integrated-extraction instance, not a replacement for
the lower-level decoded-`Database` integrity seam. It inherits
`Integrated.extract?`'s support class: index b-trees are currently an
unsupported gap, and a malformed tree root that prevents extraction is reported
as an unsupported tree gap. A checker built directly on `Integrity.check` over
a decoded `Database` can preserve finer stage tags and can diagnose some such
inputs as invalid after physical decoding. Tool-specific staged checkers should
consume `File.Operation.Outcome` directly rather than routing through this
integrated extraction bridge.

`Observation` below includes physical `rootPage`s. Equality-based
`verifyRebuild` is therefore intentionally root-sensitive: it is appropriate
for tools that preserve roots, but it will reject a valid VACUUM that compacts
or remaps roots. Such tools should either compare a normalized observation or
use `File.Operation.verifyObservationBy` with an explicit remap-aware relation. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Integrated.Operation

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.File.Operation (ByteSnapshot Outcome RebuildCertificate)

/-- Rows observed for one table root. -/
structure TableObservation where
  rootPage : Nat
  rows : List Row
  deriving DecidableEq

/-- The catalog and row observation exported at the read-only boundary. -/
structure Observation where
  schema : List SchemaRow
  tables : List TableObservation
  deriving DecidableEq

/-- The observation represented by an integrated extraction. -/
def observation (interp : Interpretation) (e : Extraction) : Observation :=
  { schema := (e.objects interp).map (·.row)
    tables := (e.tableTrees interp).map fun entry =>
      { rootPage := entry.1.1.row.rootPage
        rows := (rowsOf entry.2).map entry.1.2.row } }

/-- Read-only admission through the integrated tree extraction. Unsupported
gaps are outside the integrated class; this admission layer diagnoses no
logical invalidity. -/
def admit (interp : Interpretation) (snapshot : ByteSnapshot) : Outcome Extraction Gap Empty :=
  match extract? interp snapshot.bytes with
  | .ok e => .ok e
  | .error gap => .unsupported gap

/-- Integrated quick/full integrity verdicts through the shared operation
result shape. -/
def report (profile : Profile) (interp : Interpretation) (snapshot : ByteSnapshot) :
    Outcome Unit Gap Failure :=
  match check profile interp snapshot.bytes with
  | .pass => .ok ()
  | .unsupported gap => .unsupported gap
  | .invalid failure => .invalid failure

/-- Observe a snapshot through the same extraction used by `report`. -/
def observe (interp : Interpretation) (snapshot : ByteSnapshot) : Outcome Observation Gap Empty :=
  match admit interp snapshot with
  | .ok e => .ok (observation interp e)
  | .unsupported gap => .unsupported gap
  | .invalid impossible => nomatch impossible
  | .io failure => .io failure

/-- Diagnosed VACUUM rebuild verification failures for this bridge. -/
inductive RebuildFailure where
  | changedObservation
  deriving DecidableEq, Repr

/-- The same observation with the rebuild verifier's invalidity channel. -/
def observeForRebuild (interp : Interpretation) (snapshot : ByteSnapshot) :
    Outcome Observation Gap RebuildFailure :=
  match observe interp snapshot with
  | .ok obs => .ok obs
  | .unsupported gap => .unsupported gap
  | .invalid impossible => nomatch impossible
  | .io failure => .io failure

/-- Verify candidate VACUUM output by reobserving both source and output with
the integrated read-only observation. -/
def verifyRebuild (interp : Interpretation) (source output : ByteSnapshot) :
    Outcome (RebuildCertificate Observation) Gap RebuildFailure :=
  File.Operation.verifyObservation (observeForRebuild interp) .changedObservation source output

end Silmaril.Formats.Sqlite.Integrity.Integrated.Operation
