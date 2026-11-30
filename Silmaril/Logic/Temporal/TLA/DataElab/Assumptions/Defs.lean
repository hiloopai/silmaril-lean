module

public import Silmaril.Logic.Temporal.TLA.DataElab.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Levels.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs

/-! Constant-level module assumptions as obligations on data interpretations. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Assumptions

open Resolution

universe u

public section

inductive Diagnostic where
  | expectedAssumption (site : Site)
  | levels (diagnostic : Levels.Diagnostic)
  | lowering (diagnostic : DataElab.Diagnostic)
  deriving Repr

structure Obligation (signature : ExternalSignature) (fragment : Fragment := .core) where
  private mk ::
  /-- The original assumption unit. -/
  site : Site
  expression : CheckedExpr signature fragment

/-- A model must make the assumption hold at every flexible valuation for its
rigid assignment. External interpretations come from the caller. -/
@[expose] noncomputable def Obligation.holds {V : Type u} {signature : ExternalSignature}
    {fragment : Fragment} (obligation : Obligation signature fragment) (ops : Operations V fragment)
    (B : Booleans V) (external : ExternalInterpretation V signature) (rigid : BindingId → V) : Prop :=
  ∀ flexible, B.holds (obligation.expression.eval ops B external ⟨rigid, flexible⟩)

end

/-- Lower an anonymous assumption from a fully resolved registry or an assumption
selection. Resolution and levels check the body at its original site. Returning
an obligation makes no assertion about which rigid assignments satisfy it. -/
public def lower (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (site : Site) (fragment : Fragment := .core) :
    Except Diagnostic (Obligation signature fragment) := do
  let [.unit index] := site.path | throw (.expectedAssumption site)
  let some body := (registry.moduleAt site.moduleId).bind (·.assumptionAt index)
    | throw (.expectedAssumption site)
  let selected := (registry.moduleAt registry.root).any (·.selection.isSome)
  let levels := if selected then Levels.checkSelectedAssumption registry externalLevels
    else Levels.check registry externalLevels
  discard <| levels.mapError .levels
  let expression ← (lowerBody registry signature fragment false maxDepth site body).mapError .lowering
  return ⟨site, expression⟩

end Silmaril.Logic.Temporal.TLA.DataElab.Assumptions
