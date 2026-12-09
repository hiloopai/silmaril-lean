module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations

open DataElab

universe u

/-- A discharged premise holds wherever the host obligation's module
assumptions and local hypotheses hold. -/
public theorem Premise.holds {V : Type u} {obligation : Obligation} {premise : Proposition}
    (discharged : Premise obligation premise) (model : Interpretation V) (valuation : Valuation V)
    (assumptions : ∀ fact ∈ obligation.assumptions, fact.proposition.holds model valuation)
    (hypotheses : ∀ fact ∈ obligation.hypotheses, fact.proposition.holds model valuation) :
    premise.holds model valuation :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Premise.holds discharged model valuation
    assumptions hypotheses

/-- A host theorem certified by citing an imported theorem holds in every
interpretation: `InstanceTheorems.Import.valid` gives the imported claim, each
of its premises is discharged by a host assumption or hypothesis, and its goal
is the host goal. -/
public theorem Certificate.valid {V : Type u} {obligation : Obligation}
    (certificate : Certificate obligation) (model : Interpretation V) : obligation.Valid model :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Certificate.valid certificate model

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations
