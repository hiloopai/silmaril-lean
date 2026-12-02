module

public import Silmaril.Logic.Milawa.Level11.Envelope.Defs
public import Silmaril.Logic.Milawa.Level11.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11.Envelope

/-- The concrete history preserves every ordered goal vector and tactic. -/
def compilerTrace : Level11.Skeleton → Trace Level11.Tactic
  | .original goals => .original goals
  | .step goals tactic history => .step goals tactic (compilerTrace history)

def compilerEnvRow : Level11.Tactic → Option EnvironmentRow
  | .use proof => some (.use proof)
  | .generalizeFirst expr _ | .generalizeAll expr _ => some (.generalize expr)
  | .induct e => some (.induct e.measure e.tests e.substitutions)
  | .fertilize e => some (.fertilize e.target e.replacement)
  | .conditionalEqsubst _ e => some (.conditionalEqsubst e.hypothesis e.lhs e.rhs)
  | .world _ | .cleanup | .elim .. | .distributeAll | .splitFirst _ | .splitAll _ | .waterfall _
  | .crewriteFirst .. | .crewriteAll .. | .urewriteFirst .. | .urewriteAll .. => none

/-- The staged grammar uses the live tables for its tactic-local checks.
The envelope independently validates every world in the supplied list. -/
def compilerTacticChecks (ctx : Context) : TacticChecks Level11.Tactic :=
  ⟨fun worlds tactic old new => tactic.sourceStepOk ctx old new worlds, compilerEnvRow⟩

end Silmaril.Milawa.Level11.Envelope
