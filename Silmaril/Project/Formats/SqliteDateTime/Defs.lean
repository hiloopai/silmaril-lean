module

public import Silmaril.Formats.Sqlite.DateTime.Defs
public import Silmaril.Logic.Datetime.Defs
public import Silmaril.Machine.SQLite.DateTime.Institution.Defs

/-! # SQLite datetime adapters

The exposure signature controls which calls sentences can name. Every signature uses
the same dispatch and evaluator. The fixed instantiation uses the source core's
fixed-input profile, including its arity and unconditional NULL observations.

The zone adapter interprets explicit numeric suffixes on the proleptic Gregorian
nominal millisecond grid. Its UTC and local coordinates use 1970-01-01 00:00:00 as
zero and 86,400,000 milliseconds per day. Its coverage is bounded by SQLite's iJD
range at both ends of the conversion.
-/

@[expose] public section

namespace Silmaril.Project.Formats.SqliteDateTime

open Silmaril.Machine.SQLite.DateTime.Institution
open Silmaril.SQLite.Relational (SqlValue)
open Silmaril.Formats.Sqlite

def dispatch : FunctionName → DateTime.Function
  | .date => .date
  | .time => .time
  | .datetime => .datetime
  | .julianday => .julianday
  | .unixepoch => .unixepoch
  | .strftime => .strftime
  | .timediff => .timediff

abbrev Call (_ : FunctionName) := List SqlValue
abbrev Outcome := Except DateTime.SqlError SqlValue

/-- SQL NULL is an observed SQL value. Unsupported evaluations have no SQL observation. -/
def observe : DateTime.EvalResult → Option Outcome
  | .value value => some (.ok value)
  | .sqlError error => some (.error error)
  | .unsupported _ => none

/-- Instantiate the institution with a source evaluator at any exposure signature. -/
def model {Context : Type} (S : Signature) (eval : DateTime.Evaluator Context) :
    Model S Context Call Outcome :=
  Model.ofEvaluator S fun f context args outcome =>
    observe (eval context (dispatch f) args) = some outcome

def fixedModel (S : Signature) : Model S Unit Call Outcome :=
  model S (fun _ => DateTime.evalFixed)

/-- Rebase integer milliseconds from Julian day zero at noon to the Unix epoch. -/
def nominalMillis (jd : DateTime.IJD) : Int := jd - DateTime.unixEpoch

def OnGrid (ms : Int) : Prop := DateTime.validIJD (DateTime.unixEpoch + ms) = true

instance (ms : Int) : Decidable (OnGrid ms) := by
  unfold OnGrid
  infer_instance

/-- A suffix offset in signed whole minutes east of UTC. SQLite accepts through ±14:59. -/
abbrev FixedOffset := {minutes : Int // -899 ≤ minutes ∧ minutes ≤ 899}

/-- Forward zone readings add the offset to UTC. Inverse resolution is complete on
the stated local domain, where both the local reading and its unique UTC preimage
are in range. The grid has exact millisecond precision and uniform nominal days. -/
def fixedOffsetZone (offset : FixedOffset) : Silmaril.Logic.Datetime.ZoneSemantics Int Int where
  instantCovered := {utc | OnGrid utc ∧ OnGrid (utc + offset.val * 60000)}
  localAt utc :=
    if OnGrid utc ∧ OnGrid (utc + offset.val * 60000) then some (utc + offset.val * 60000)
    else none
  localComplete := {wall | OnGrid wall ∧ OnGrid (wall - offset.val * 60000)}
  covered_of_localAt := by
    intro utc wall h
    split at h <;> first | assumption | cases h

end Silmaril.Project.Formats.SqliteDateTime
