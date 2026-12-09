module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems

open DataElab Resolution

universe u

/-- A term accepted by `renames` evaluates like the library term with every
library constant read at its replacement. -/
public theorem eval_of_renames {V : Type u} {rename : BindingId → Option BindingId}
    (ops : Operations V .core) (B : Booleans V) (external : ExternalInterpretation V noPrimitives)
    (valuation : Valuation V) (library host : Term noPrimitives)
    (renamed : renames rename library host = true) (witnesses : Nat → V) (target : BindingId → V) :
    host.eval ops B external valuation witnesses target =
      library.eval ops B external (renamedValuation rename valuation) witnesses target :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.eval_of_renames ops B external valuation
    library host renamed witnesses target

/-- Renaming preserves validity: a valuation of the host is read as a valuation
of the library, which satisfies the library claim. -/
public theorem Claim.valid_of_renames {V : Type u} {model : Interpretation V}
    {rename : BindingId → Option BindingId} {library host : Claim}
    (valid : library.Valid model) (renamed : library.renames rename host = true) :
    host.Valid model :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Claim.valid_of_renames valid renamed

/-- A certified theorem without local hypotheses: its preceding module
assumptions give its goal in every interpretation. -/
public theorem libraryClaim_valid {V : Type u} {obligation : Obligation}
    (certificate : ExactCertificate obligation) (noHypotheses : obligation.hypotheses = [])
    (model : Interpretation V) : (libraryClaim obligation).Valid model :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.libraryClaim_valid certificate
    noHypotheses model

/-- Specifying Systems §17.5.5 adds every assumption of the instantiated module,
including those after the theorem, as a premise. That form follows by weakening. -/
public theorem Claim.Valid.weaken {V : Type u} {model : Interpretation V} {claim : Claim}
    (valid : claim.Valid model) {premises : List Proposition}
    (subset : claim.premises ⊆ premises) : (Claim.mk premises claim.goal).Valid model :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Claim.Valid.weaken valid subset

/-- An imported theorem holds in the host only as a conditional judgment: the
replayed premises give the replayed goal. -/
public theorem Import.valid {V : Type u} (imported : Import) (model : Interpretation V) :
    imported.host.Valid model :=
  Claim.valid_of_renames (libraryClaim_valid imported.certificate imported.noHypotheses model)
    imported.renamed

/-- A host claim that matches the imported claim exactly is valid. -/
public theorem Discharged.valid {V : Type u} (discharged : Discharged) (model : Interpretation V) :
    discharged.claim.Valid model :=
  Claim.valid_of_renames (discharged.imported.valid model) discharged.discharged

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems
