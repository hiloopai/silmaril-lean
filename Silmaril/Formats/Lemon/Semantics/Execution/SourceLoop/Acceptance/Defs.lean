module
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Sequence.Defs
public import Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Defs

@[expose] public section
namespace Silmaril.Formats.Lemon.Semantics

open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushQueries PushTable)
open Silmaril.Formats.Lemon.Runtime

/-- A complete source-loop acceptance under the syntax hooks. All calls have
bounded source returns, the final EOF accepts, and the accumulated events are
the specified trace. Keep the exact call reports for the full request list. -/
def SourceAccepted {T : Type} (table : PushTable) (capacity fuel : Nat)
    (tokens : List (Token T)) (eof : T) (trace : Trace T) : Prop :=
  let machine := table.machine Tree.leaf
  let hooks := syntaxHooks table
  let calls := tokens.map Token.call
  let endInput : Token T := ⟨"", eof⟩
  ∃ report,
    SourceLoop.Sequence machine hooks.handler capacity fuel endInput () calls (Parser.init ()) () report ∧
    SyntaxReport.ofPush report.summary = ⟨.accepted, [], (), trace⟩ ∧
    report.calls = runPushes machine hooks capacity (completeRequests fuel endInput () calls) (Parser.init ()) () ∧
    report.calls.getLast?.map (·.halt) = some .accepted ∧
    report.calls.flatMap (·.events) = trace

/-- The local query facts needed to transfer a checked policy to the
source driver. Production shapes are used at policy occurrences, and
target validity is needed along policy shifts and gotos. -/
structure QueryBridge (source reference : PushQueries) (policy : Policy PushControl) : Prop where
  decide : ∀ control look, source.decide control (keyInput look) = reference.decide control (keyInput look)
  production : ∀ id prod, policy.production id = some prod →
    source.production id = reference.production id
  shiftValid : ∀ q look target, (policy.select q look).2 = .shift target →
    reference.validTarget target = true → source.validTarget target = true
  goto : ∀ q id prod target, policy.production id = some prod →
    policy.goto q prod.lhs = some target →
    reference.goto id q = target ∧ reference.validTarget target = true →
    source.goto id q = target ∧ source.validTarget target = true

end Silmaril.Formats.Lemon.Semantics
