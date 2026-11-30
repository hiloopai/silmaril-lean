module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Thms
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Sequence.Thms

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon.Table (Key RuleId)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl)
open Silmaril.Formats.Lemon.Runtime

/-- Compare complete-stream calls of the decoded emitted machine to the
normalized interpreter, retaining each original report and all events. -/
public theorem Profile.sourceSequence_iff {C A T V W O : Type} (profile : Profile)
    (shiftValue : T → V) (hooks : Hooks C A PushControl Key RuleId T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall Key T A))
    (parser : Parser C A PushControl Key V) (world : W) (report : CompleteReport C A PushControl Key RuleId V W O) :
    (match (profile.source.pushTable profile.normalized.logicalStateCount profile.grammar).map
        (fun table => table.machine shiftValue) with
      | none => False
      | some machine =>
        SourceLoop.Sequence machine hooks.handler capacity fuel eof eofExtra tokens parser world report) ↔
      runComplete ((profile.normalized.tables.forPush profile.grammar).machine shiftValue)
        hooks capacity fuel eof eofExtra tokens parser world = report ∧
      ∀ call ∈ report.calls, call.halt.returned := by
  rw [profile.machine_eq]
  exact SourceLoop.sequence_iff _ hooks capacity fuel eof eofExtra tokens parser world report

/-- A bounded source sequence through an accepting EOF gives the same
reports and events as replaying every normalized call. -/
public theorem Profile.sourceAccepted_replay {C A T V W O : Type} (profile : Profile)
    (shiftValue : T → V) (hooks : Hooks C A PushControl Key RuleId T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall Key T A))
    (parser : Parser C A PushControl Key V) (world : W) (report : CompleteReport C A PushControl Key RuleId V W O)
    (source : match (profile.source.pushTable profile.normalized.logicalStateCount profile.grammar).map
        (fun table => table.machine shiftValue) with
      | none => False
      | some machine =>
        SourceLoop.Sequence machine hooks.handler capacity fuel eof eofExtra tokens parser world report)
    (full : report.calls.length = tokens.length + 1)
    (last : report.calls.getLast?.map (·.halt) = some .accepted) :
    let machine := (profile.normalized.tables.forPush profile.grammar).machine shiftValue
    let replay := runPushes machine hooks capacity (completeRequests fuel eof eofExtra tokens) parser world
    report.summary.halt = .accepted ∧ report.calls = replay ∧
      report.summary.events = replay.flatMap (·.events) := by
  rw [profile.machine_eq] at source
  exact SourceLoop.accepted_replay _ hooks capacity fuel eof eofExtra source full last

end Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
