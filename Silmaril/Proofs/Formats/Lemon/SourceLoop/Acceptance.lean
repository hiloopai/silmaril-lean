module
public import Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Acceptance.Defs
import Silmaril.Formats.Lemon.Runtime.SourceLoop.Sequence.Thms
import Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Thms

namespace Silmaril.Proofs.Formats.Lemon.SourceLoop

open Silmaril.Formats.Lemon.Semantics
open Silmaril.Formats.Lemon.Table (Key)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushQueries PushTable)
open Silmaril.Formats.Lemon.Runtime
open Silmaril.Formats.Lemon.Runtime.SourceLoop (accepted_calls sequence_iff summary_events)

public theorem sourceAccepted_iff_run {T : Type} (table : PushTable) {capacity : Nat}
    (positive : 0 < capacity) (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    SourceAccepted table capacity fuel tokens eof trace ↔
      run table capacity fuel eof tokens [] = ⟨.accepted, [], (), trace⟩ := by
  let machine := table.machine (Tree.leaf (T := T))
  let hooks := syntaxHooks (T := T) table
  let calls := tokens.map Token.call
  let endInput : Token T := ⟨"", eof⟩
  have fit : (Parser.init () : Parser Unit Unit PushControl Key (Tree T)).stack.length + 1 ≤ capacity :=
    positive
  have project := runCompleteSyntax_eq_run table capacity fuel eof tokens (Parser.init ()) fit
  change SyntaxReport.ofPush (runCompleteSyntax table capacity fuel eof tokens (Parser.init ())).summary =
    run table capacity fuel eof tokens [] at project
  rw [← project]
  let report := runComplete machine hooks capacity fuel endInput () calls (Parser.init ()) ()
  change SourceAccepted table capacity fuel tokens eof trace ↔
    SyntaxReport.ofPush report.summary = ⟨.accepted, [], (), trace⟩
  constructor
  · rintro ⟨sourceReport, source, summary, _, _, _⟩
    have replay := (sequence_iff machine hooks capacity fuel
      endInput () calls (Parser.init ()) () sourceReport).mp source
    have sameReport : report = sourceReport := replay.1
    simpa only [sameReport] using summary
  · intro summary
    have accepted : report.summary.halt = .accepted := congrArg Report.halt summary
    obtain ⟨allCalls, last, returned⟩ :=
      accepted_calls machine hooks capacity fuel endInput () calls (Parser.init ()) () accepted
    have events : report.calls.flatMap (·.events) = trace :=
      (summary_events machine hooks capacity fuel endInput () calls (Parser.init ()) ()).symm.trans
        (congrArg Report.events summary)
    exact ⟨report, (sequence_iff machine hooks capacity fuel
      endInput () calls (Parser.init ()) () report).mpr ⟨rfl, returned⟩, summary, allCalls, last, events⟩

public theorem agreement_of_queries {source reference : PushQueries}
    {policy : Policy PushControl} (bridge : QueryBridge source reference policy)
    (certified : QueryAgreement reference policy) : QueryAgreement source policy where
  initial := certified.initial
  decide q look := (bridge.decide q look).trans (certified.decide q look)
  production id prod shape := (bridge.production id prod shape).trans
    (certified.production id prod shape)
  shiftValid q look target chosen :=
    bridge.shiftValid q look target chosen (certified.shiftValid q look target chosen)
  goto q id prod target shape edge :=
    bridge.goto q id prod target shape edge (certified.goto q id prod target shape edge)

end Silmaril.Proofs.Formats.Lemon.SourceLoop
