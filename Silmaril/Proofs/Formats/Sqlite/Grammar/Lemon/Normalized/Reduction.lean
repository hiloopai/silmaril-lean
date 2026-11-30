module
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.AuxLemma

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized

public meta section

open Lean Elab Meta Tactic

/-- Ask the kernel to check reflexivity at a closed certificate equality.
The elaborator supplies no result from native evaluation. -/
elab "replay_normalized" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (carrier, _, expected) := type.eq? | throwError "expected a closed equality"
  if type.hasFVar || type.hasMVar then throwError "expected a closed equality"
  let proof := mkApp2 (mkConst ``Eq.refl [← getLevel carrier]) carrier expected
  let lemma ← mkAuxLemma [] type proof
  goal.assign (mkConst lemma)
  replaceMainGoal []

end

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized
