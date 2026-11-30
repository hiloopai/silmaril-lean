module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Thms
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Thms

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon.Table (Key RuleId)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl)
open Silmaril.Formats.Lemon.Runtime

/-- For either pinned profile, a finite return of the template loop using
the decoded emitted table has exactly the normalized interpreter report,
and any completed report has such a source trace within its fuel budget. -/
public theorem Profile.sourcePush_iff {C A T V W O : Type} (profile : Profile)
    (shiftValue : T → V) (hooks : Hooks C A PushControl Key RuleId T V W O)
    (capacity fuel : Nat) (input : Input Key T) (extra : A)
    (parser : Parser C A PushControl Key V) (world : W)
    (report : Report (Parser C A PushControl Key V) W Key RuleId O) :
    (match (profile.source.pushTable profile.normalized.logicalStateCount profile.grammar).map
        (fun table => table.machine shiftValue) with
      | none => False
      | some machine =>
        ∃ count ≤ fuel, SourceLoop.Push machine hooks.handler capacity input extra parser world count report) ↔
      runPush ((profile.normalized.tables.forPush profile.grammar).machine shiftValue)
        hooks capacity fuel input extra parser world = report ∧ report.halt.returned := by
  rw [profile.machine_eq]
  exact SourceLoop.runPush_iff _ hooks capacity fuel input extra parser world report

end Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
