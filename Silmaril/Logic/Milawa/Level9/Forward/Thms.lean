module

public import Silmaril.Logic.Milawa.Level9.Forward.Defs
public import Silmaril.Logic.Milawa.Level8.Wrapper.Defs
import Silmaril.Proofs.Logic.Milawa.Level9.Forward

public section

namespace Silmaril.Milawa.Level9.Forward

open Level8 (Trace)

theorem restore_checked {ctx : Context} (ready : Level8.Wrapper.SourceContext ctx)
    {traces : List Trace} {done : List Term} {residual : Level1.Appeal} {initial : Formula}
    (guards : traces.all (traceOk ctx) = true) (doneWF : done.all (Level8.termAtbl ctx) = true)
    (initialEq : Level8.clause ((traces.map (·.header.rhs)).reverse ++ done) = some initial)
    (accepted : Level1.level.Accepts ctx residual initial) :
    ∃ goal proof, ClauseRewrite.stateGoal (traces.map (·.header.lhs)) done = some goal ∧
      restore ctx done residual traces = some proof ∧ Level1.level.Accepts ctx proof goal :=
  Proofs.restoreChecked ready guards doneWF initialEq accepted

end Silmaril.Milawa.Level9.Forward
