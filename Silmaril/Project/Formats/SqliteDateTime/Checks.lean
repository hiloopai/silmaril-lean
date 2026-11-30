module

import Silmaril.Formats.Sqlite.DateTime.Thms
import Silmaril.Project.Formats.SqliteDateTime.Thms
meta import Silmaril.Project.Formats.SqliteDateTime.Defs

namespace Silmaril.Project.Formats.SqliteDateTime

open Silmaril.Formats.Sqlite
open Silmaril.Logic.Datetime (Observation)
open Silmaril.Machine.SQLite.DateTime.Institution
open Silmaril.SQLite.Relational (SqlValue)

private def text (s : String) : SqlValue := .text (.utf8 s)
private def eval : DateTime.Evaluator Unit := fun _ => DateTime.evalFixed
private def datetimeOnly : Signature := {.datetime}
private def exposed : Signature := {.date, .time, .datetime, .julianday, .timediff}

private theorem included : datetimeOnly ⊆ exposed := by simp [datetimeOnly, exposed]

private def input := "1970-01-01 00:00:00.125+00:30"
private def malformed := "1970-01-01 00:00:60+00:30"
private def datetime : datetimeOnly.Symbol := ⟨.datetime, by simp [datetimeOnly]⟩

private def query : Sentence datetimeOnly Unit Call Outcome :=
  .conj
    (.atom ⟨datetime, (), [text malformed], .ok .null⟩)
    (.neg (.atom ⟨datetime, (), [text malformed], .error (.wrongArity .datetime 1)⟩))

example : (query.translate included).Holds (fixedModel exposed) := by
  apply (holds_translate_iff included eval query).2
  refine ⟨?_, ?_⟩
  · exact (eval_value_iff eval datetime _ _ _).2 (by decide +kernel)
  · exact fun h => (by decide +kernel : eval () .datetime [text malformed] ≠
      .sqlError (.wrongArity .datetime 1)) ((eval_error_iff eval datetime _ _ _).1 h)

-- Exercise the executable Gregorian and SQL rendering paths through the adapter.
#guard observe (DateTime.evalFixed (dispatch .date) [text "2024-02-29"]) =
  some (.ok (text "2024-02-29"))
#guard observe (DateTime.evalFixed (dispatch .time) [text "00:01"]) =
  some (.ok (text "00:01:00"))
#guard observe (DateTime.evalFixed (dispatch .datetime) [text input]) =
  some (.ok (text "1969-12-31 23:30:00"))

example : (fixedModel exposed).eval ⟨.time, by simp [exposed]⟩ ()
    [text "12:34:60"] (.ok .null) :=
  (eval_value_iff eval _ _ _ _).2 (by decide +kernel)

example : (fixedModel exposed).eval ⟨.timediff, by simp [exposed]⟩ ()
    [.null] (.error (.wrongArity .timediff 1)) :=
  (eval_error_iff eval _ _ _ _).2 (by decide +kernel)

example : ∀ outcome, ¬ (fixedModel exposed).eval ⟨.julianday, by simp [exposed]⟩ ()
    [text "1970-01-01"] outcome :=
  (no_observation_iff eval _ _ _).2 ⟨.function .julianday, by decide +kernel⟩

example : ∀ outcome, ¬ (fixedModel exposed).eval ⟨.datetime, by simp [exposed]⟩ ()
    [text "now"] outcome :=
  (no_observation_iff eval _ _ _).2 ⟨.currentTime, by decide +kernel⟩

private def offset : FixedOffset := ⟨30, by decide⟩

private def wall : DateTime.IJD := DateTime.midnight 0 + 125
private def utc : DateTime.IJD := DateTime.applyTimezoneOffset wall offset.val

#guard (DateTime.parseFixedText input).bind (·.computeJD.iJD) = some utc

/-- The parsed suffix and fractional second give the offset and millisecond of day
for the epoch-midnight example. The normalized UTC result is on Gregorian day −1. -/
example :
    (((DateTime.parseFixedTime "00:00:00.125+00:30").bind fun state =>
      state.hms.map fun hms => (state.tzMinutes, DateTime.secondsToMilliseconds hms.seconds)) =
      some (offset.val, 125)) ∧
    DateTime.splitIJD utc = (-1, 84600125) ∧
    (Observation.candidatesEq (nominalMillis wall) {nominalMillis utc}).Holds
      (fixedOffsetZone offset) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (fixedOffset_resolves _ offset (by decide +kernel) (by decide +kernel)).2

-- A positive suffix at the first iJD tick would resolve below the modeled UTC grid.
example : (fixedOffsetZone offset).localAt
    (nominalMillis (DateTime.applyTimezoneOffset 0 offset.val)) = none := by decide +kernel

end Silmaril.Project.Formats.SqliteDateTime
