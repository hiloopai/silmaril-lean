module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Defs

namespace Silmaril.Logic.Temporal.TLA.DataElab.Temporal

open Resolution

-- The temporal data profile lives below the general temporal logic namespace.
set_option linter.dupNamespace false

/-- Select an action with the certified predecessor profile and INSTANCE replay.
The reserved standard IDs must identify the intact pinned parsed sources. The
whole graph is level-checked against its source declarations before overrides
are used for executable data terms. -/
public def lowerActionWithPredecessor (registry : CheckedRegistry)
    (externalLevels : Levels.ExternalLevels) (additional : ExternalSignature) (maxDepth : Nat)
    (id : BindingId) : Except Diagnostic (CheckedAction (Sequences.parsedSignature additional) .collections) := do
  let (ctx, site, body) ← select registry externalLevels (Sequences.parsedSignature additional) id
  return ⟨← lowerPredicate { ctx with allowInstances := true }
    { lowering := NamedFunctions.Source.parsedLowering registry additional } .action maxDepth site body⟩

/-- Select a formula with the same predecessor profile in each state and action
subexpression, including INSTANCE actuals and WITH replacements. -/
public def lowerFormulaWithPredecessor (registry : CheckedRegistry)
    (externalLevels : Levels.ExternalLevels) (additional : ExternalSignature) (maxDepth : Nat)
    (id : BindingId) : Except Diagnostic (CheckedFormula (Sequences.parsedSignature additional) .collections) := do
  let (ctx, site, body) ← select registry externalLevels (Sequences.parsedSignature additional) id
  return ⟨← lowerForm { ctx with allowInstances := true }
    { lowering := NamedFunctions.Source.parsedLowering registry additional } maxDepth site body⟩

/-- Lower an original anonymous theorem statement with the predecessor and
INSTANCE profiles enabled throughout its temporal formula. -/
public def lowerStatementWithPredecessor (registry : CheckedRegistry)
    (externalLevels : Levels.ExternalLevels) (additional : ExternalSignature) (maxDepth : Nat)
    (site : Site) : Except Diagnostic (CheckedFormula (Sequences.parsedSignature additional) .collections) := do
  let body ← statementBody registry site
  let ctx ← checkedContext registry externalLevels (Sequences.parsedSignature additional)
  return ⟨← lowerForm { ctx with allowInstances := true }
    { lowering := NamedFunctions.Source.parsedLowering registry additional } maxDepth (site.child .body) body⟩

end Silmaril.Logic.Temporal.TLA.DataElab.Temporal
