module
public import Silmaril.Formats.Lemon.Runtime.Execution.Defs
import Silmaril.Proofs.Formats.Lemon.Runtime.Execution

namespace Silmaril.Formats.Lemon.Runtime

variable {C A K S R T V W O : Type}

/-- A completed execution has the abstract feed trace with the same events,
result stack and world, under the fixed-capacity precondition. -/
public theorem runFeed_sound (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T)
    (fuel : Nat) (stack : List (Entry K S V)) (world : W) :
    let report := runFeed machine hooks capacity context extra input fuel stack world
    stack.length + 1 ≤ capacity → report.halt.returned →
    Feed machine hooks.handler capacity context extra input stack world
      report.state report.world report.events :=
  Proofs.runFeed_sound machine hooks capacity context extra input fuel stack world

public theorem runPush_sound (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (input : Input S T) (extra : A) (parser : Parser C A K S V) (world : W)
    (fit : parser.stack.length + 1 ≤ capacity) :
    let report := runPush machine hooks capacity fuel input extra parser world
    report.halt.returned →
    Push machine hooks.handler capacity input extra parser world report.state report.world
      report.events := by
  simp only [runPush, ite_eq_left fit, Push, true_and]
  exact runFeed_sound machine hooks capacity parser.context extra input fuel parser.stack world fit

end Silmaril.Formats.Lemon.Runtime
