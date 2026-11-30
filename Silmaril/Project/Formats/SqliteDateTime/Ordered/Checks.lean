module

import Silmaril.Formats.Sqlite.DateTime.Effects.Interaction.Thms
import all Silmaril.Formats.Sqlite.DateTime.Effects.SQL.Defs
import all Silmaril.Formats.Sqlite.DateTime.Pure.Input
import all Silmaril.Formats.Sqlite.DateTime.Pure.Number
import Silmaril.Project.Formats.SqliteDateTime.Ordered.Thms
meta import Silmaril.Formats.Sqlite.DateTime.Effects.SQL.Defs
meta import Silmaril.Project.Formats.SqliteDateTime.Defs

namespace Silmaril.Project.Formats.SqliteDateTime.Ordered

open Silmaril.Formats.Sqlite.DateTime
open Silmaril.Formats.Sqlite.DateTime.Effects
open Silmaril.Machine.SQLite.DateTime.Institution
open Silmaril.SQLite.Relational (SqlValue)

private def text (s : String) : SqlValue := .text (.utf8 s)
private def policy : SQL.Context := ⟨{}, .ordinary, ⟨2, true⟩, .statement,
  ⟨.localtimeR, true, false, .off⟩⟩
private def blocked : Interaction.Handler Nat := fun _ _ => none
private def context (handler : Interaction.Handler Nat) (cache : ClockCache := .beginStep) :
    Context Nat := ⟨policy, cache, 0, handler.graph⟩
private def full : Signature := Set.univ
private def symbol (f : FunctionName) : full.Symbol := ⟨f, by simp [full]⟩

private def replay (f : FunctionName) (args : Call f)
    (handler : Interaction.Handler Nat := blocked) (cache : ClockCache := .beginStep) :
    Option (List Event × (EvalResult × ClockCache) × Nat) :=
  Interaction.run handler (SQL.eval policy cache (dispatch f) args) 0

private def outcome (f : FunctionName) (args : Call f) : Option Outcome :=
  (replay f args).bind fun (_, (result, _), _) => observe result

#guard outcome .date [text "2024-02-29"] = some (.ok (text "2024-02-29"))
#guard outcome .time [text "12:34"] = some (.ok (text "12:34:00"))
#guard outcome .datetime [text "1970-01-01 00:00:00+00:30"] =
  some (.ok (text "1969-12-31 23:30:00"))
#guard outcome .julianday [text "1970-01-01"] = some (.ok (.ofRealBits 0x41429ec5c0000000))
#guard outcome .unixepoch [text "1970-01-01"] = some (.ok (.integer 0))
#guard outcome .strftime [text "%F", text "2024-02-29"] = some (.ok (text "2024-02-29"))
#guard outcome .timediff [text "2000-01-02", text "2000-01-01"] =
  some (.ok (text "+0000-00-01 00:00:00.000"))

private def raw (f : FunctionName) (args : Call f) (cache : ClockCache := .beginStep) :
    Option EvalResult :=
  (replay f args blocked cache).map (·.2.1.1)

private theorem runs_of_raw {f : FunctionName} {args : Call f} {cache : ClockCache}
    {result : EvalResult} (h : raw f args cache = some result) :
    ∃ completed, (context blocked cache).Runs f args completed ∧ completed.result = result := by
  unfold raw at h
  generalize run : replay f args blocked cache = output at h
  obtain _ | ⟨trace, ⟨value, updated⟩, final⟩ := output
  · cases h
  · exact ⟨⟨trace, value, updated, final⟩, (Interaction.run_iff blocked).1 run, Option.some.inj h⟩

private theorem raw_of_runs {f : FunctionName} {args : Call f} {cache : ClockCache}
    {completed : Completed Nat} (runs : (context blocked cache).Runs f args completed) :
    raw f args cache = some completed.result :=
  congrArg (Option.map fun output : List Event × (EvalResult × ClockCache) × Nat => output.2.1.1)
    ((Interaction.run_iff blocked).2 runs)

example : (model full).eval (symbol .datetime) (context blocked)
    [text "not a date", text "localtime"] (.ok .null) :=
  (eval_value_iff (symbol .datetime) _ _ _).2 (runs_of_raw (by decide +kernel))

example : (model full).eval (symbol .timediff) (context blocked) [.null]
    (.error (.wrongArity .timediff 1)) :=
  (eval_error_iff (symbol .timediff) _ _ _).2 (runs_of_raw (by decide +kernel))

private def sample : IJD := unixEpoch + 1123
private def shifted : BrokenDown := BrokenDown.ofUnixSecond (1 - 1800)

-- The provider only answers the zone request after it has answered the clock.
private def scripted : Interaction.Handler Nat
  | 0, .currentTimeInt64 => some (.ok (Int64.ofInt sample), 1)
  | 1, .localtime .localtimeR 1 => some (some shifted, 2)
  | _, _ => none

#guard
  match replay .datetime [text "subsec", text "localtime", text "+1 minute"] scripted with
  | some ([⟨.currentTimeInt64, .ok clock⟩, ⟨.localtime .localtimeR 1, some civil⟩],
      (result, cache), final) =>
    decide (clock = Int64.ofInt sample ∧ civil = shifted ∧
      observe result = some (.ok (text "1969-12-31 23:31:01.123")) ∧
      cache = ⟨sample⟩ ∧ final = 2)
  | _ => false

private def resetReply : BrokenDown := BrokenDown.ofUnixSecond 946684800

private def utcAtMidnight : Interaction.Handler Nat
  | 0, .localtime .localtimeR 946684800 => some (some resetReply, 1)
  | _, _ => none

-- The source tests cover all three start modifiers at both grid bounds.
#guard
  let args := [.integer 0, text "-1 day", text "start of month"]
  match replay .datetime args utcAtMidnight,
      replay .datetime (args ++ [text "localtime", text "subsec"]) utcAtMidnight with
  | some ([], (.value .null, before), 0),
      some ([⟨.localtime .localtimeR 946684800, some reply⟩], (result, after), 1) =>
    decide (reply = resetReply ∧ before = .beginStep ∧ after = .beginStep ∧
      observe result = some (.ok (text "2000-01-01 00:00:00.000")))
  | _, _ => false

private def outOfRange : ClockCache := ⟨9223372036854775807⟩

#guard raw .strftime [text "%F %s"] outOfRange =
  some (.value (text "0000-00-00 946684800"))
#guard raw .strftime [text "%F %s", text "now"] outOfRange = some (.value .null)

#guard raw .datetime [text "now", text "+00:01"] outOfRange = some (.unsupported .modifiers)

example : ∀ outcome, ¬ (model full).eval (symbol .datetime) (context blocked) [] outcome := by
  apply (no_observation_iff (symbol .datetime) _ _).2
  intro completed runs
  have missing : raw .datetime [] = none := by decide +kernel
  cases (raw_of_runs runs).symm.trans missing

end Silmaril.Project.Formats.SqliteDateTime.Ordered
