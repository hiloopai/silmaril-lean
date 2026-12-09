module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Defs
import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Thms
import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Thms

namespace Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations

open Silmaril.Logic.Temporal.TLA.ProofFrontEnd
open Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems
open Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant
open Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations
open Silmaril.Logic.Temporal.TLA.DataElab
open Silmaril.Logic.Temporal.TLA Resolution

universe u

/-- Terms that `renames some` relates hold together. -/
private theorem holds_of_same {V : Type u} {left right : Proposition}
    (same : renames some left.term right.term = true) (model : Interpretation V)
    (valuation : Valuation V) : right.holds model valuation ↔ left.holds model valuation := by
  unfold Proposition.holds CheckedExpr.eval
  rw [eval_of_renames _ _ _ _ _ _ same]
  cases valuation
  rfl

public theorem Citation.goal_holds {V : Type u} (citation : Citation) (model : Interpretation V)
    (valuation : Valuation V) (facts : ∀ fact ∈ citation.facts, fact.holds model valuation) :
    citation.imported.host.goal.holds model valuation :=
  citation.imported.valid model valuation fun premise member =>
    let ⟨fact, cited, same⟩ := citation.premises premise member
    (holds_of_same same model valuation).mpr (facts fact cited)

end Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations
