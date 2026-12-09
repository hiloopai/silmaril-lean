module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Defs
import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Thms

namespace Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations

open Silmaril.Logic.Temporal.TLA.ProofFrontEnd
open Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems
open Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations
open Silmaril.Logic.Temporal.TLA.DataElab
open Silmaril.Logic.Temporal.TLA Resolution

universe u

private theorem renamedValuation_some {V : Type u} (valuation : Valuation V) :
    renamedValuation some valuation = valuation := by
  cases valuation
  rfl

/-- Terms that `renames some` relates hold together. -/
public theorem holds_of_same {V : Type u} {left right : Proposition}
    (same : renames some left.term right.term = true) (model : Interpretation V)
    (valuation : Valuation V) : right.holds model valuation ↔ left.holds model valuation := by
  unfold Proposition.holds CheckedExpr.eval
  rw [eval_of_renames _ _ _ _ _ _ same, renamedValuation_some]

/-- A discharged premise holds wherever the host context does. -/
public theorem Premise.holds {V : Type u} {obligation : Obligation} {premise : Proposition}
    (discharged : InstanceCitations.Premise obligation premise) (model : Interpretation V)
    (valuation : Valuation V)
    (assumptions : ∀ fact ∈ obligation.assumptions, fact.proposition.holds model valuation)
    (hypotheses : ∀ fact ∈ obligation.hypotheses, fact.proposition.holds model valuation) :
    premise.holds model valuation :=
  match discharged with
  | .assumption fact inScope same =>
    (holds_of_same same model valuation).mpr (assumptions fact inScope)
  | .hypothesis fact inScope same =>
    (holds_of_same same model valuation).mpr (hypotheses fact inScope)

/-- The imported claim, its discharged premises and the matching goal give the
host judgment. -/
public theorem Certificate.valid {V : Type u} {obligation : Obligation}
    (certificate : Certificate obligation) (model : Interpretation V) :
    obligation.Valid model := by
  intro valuation assumptions hypotheses
  have goal := certificate.imported.valid model valuation fun premise member =>
    Premise.holds (certificate.premises premise member) model valuation assumptions hypotheses
  exact (holds_of_same certificate.goal model valuation).mpr goal

end Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations
