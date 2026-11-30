module
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Defs
import Silmaril.Proofs.Formats.Lemon.Runtime.SourceLoop

namespace Silmaril.Formats.Lemon.Runtime.SourceLoop

variable {C A K S R T V W O : Type}

/-- Every source return from a fitting, aligned cursor replays with any
decision budget at least as large as the source iteration count. -/
public theorem returns_runFeed (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T)
    {count : Nat} {cursor : Cursor K S V W} {report : Report (List (Entry K S V)) W S R O}
    (trace : Returns machine hooks.handler capacity context extra input count cursor report)
    (fuel : Nat) (budget : count ≤ fuel)
    (aligned : cursor.action = machine.top cursor.stack) (fit : cursor.stack.length + 1 ≤ capacity) :
    runFeed machine hooks capacity context extra input fuel cursor.stack cursor.world = report :=
  Proofs.returns_runFeed machine hooks capacity context extra input trace fuel budget aligned fit

/-- Bounded source returns are exactly completed interpreter reports under
the same decoded machine and functional hooks. This compares the halt, final
stack and bindings, world, and ordered events. -/
public theorem runPush_iff (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (input : Input S T) (extra : A) (parser : Parser C A K S V)
    (world : W) (report : Report (Parser C A K S V) W S R O) :
    (∃ count ≤ fuel, Push machine hooks.handler capacity input extra parser world count report) ↔
      runPush machine hooks capacity fuel input extra parser world = report ∧ report.halt.returned :=
  Proofs.runPush_iff machine hooks capacity fuel input extra parser world report

end Silmaril.Formats.Lemon.Runtime.SourceLoop
