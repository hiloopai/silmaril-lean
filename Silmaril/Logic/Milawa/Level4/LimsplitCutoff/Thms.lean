module

public import Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Defs
import Silmaril.Proofs.Logic.Milawa.Level4.LimsplitCutoff

public section

namespace Silmaril.Milawa.Level4.LimsplitCutoff

theorem sourceOk_iff (input : Input) : sourceOk input = true ↔ SourceGuard input :=
  Proofs.sourceOk_iff input

/-- Construct a checked Level 1 appeal from a checked child and the two formula
equations of the cutoff rule. The output uses the same context as the child. -/
-- Keep the compiler from inlining the privately imported implementation into callers.
@[noinline] def build {ctx : Context} {todo done : List Term} {child claim : Formula}
    (source : clauseFormula (done.reverse ++ todo) = some child)
    (target : splitGoal todo done = some claim)
    (premise : {appeal : Level1.Appeal // Level1.level.Accepts ctx appeal child}) :
    {appeal : Level1.Appeal // Level1.level.Accepts ctx appeal claim} :=
  Proofs.build source target premise

/-- Every locally accepted cutoff step preserves contextual Level 1 derivability. -/
theorem derives {ctx : Context} {input : Input} (localOk : sourceOk input = true)
    (premises : ∀ child ∈ input.premises, Level1.Derives ctx child) :
    Level1.Derives ctx input.claim :=
  Proofs.derives localOk premises

end Silmaril.Milawa.Level4.LimsplitCutoff
