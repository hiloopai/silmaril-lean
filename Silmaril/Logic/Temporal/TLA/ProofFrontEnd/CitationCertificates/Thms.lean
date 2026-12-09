module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.Defs
public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates

open DataElab DataElab.Temporal TemporalInvariant TemporalCitations

universe u

variable {V : Type u}

/-- A derivation accepted by `check` proves its goal from its context in every
interpretation. -/
public theorem Derivation.sound (model : Interpretation V) (derivation : Derivation)
    (context : List Formula) (goal : Formula) (checked : derivation.check context goal = true)
    (valuation : Valuation V) (holds : ∀ formula ∈ context, Formula.holds model valuation formula) :
    Formula.holds model valuation goal :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.Derivation.sound model derivation
    context goal checked valuation holds

/-- A passing import check gives the substituted judgment in every
interpretation. The library statement is proved by the recorded derivation,
not taken from the certificate, and is transported to the host along the
substitution by `InstanceTheorems.eval_of_renames`. -/
public theorem ImportCertificate.valid {certificate : ImportCertificate}
    (checked : certificate.check = true) (model : Interpretation V) : certificate.Valid model :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.ImportCertificate.valid checked model

/-- A passing leaf check gives the substituted goal wherever the cited facts
hold: each substituted premise is one of them. -/
public theorem LeafCertificate.goal_holds {certificate : LeafCertificate}
    (checked : certificate.check = true) (model : Interpretation V) (valuation : Valuation V)
    (facts : ∀ fact ∈ certificate.facts, Formula.holds model valuation fact) :
    Formula.holds model valuation certificate.imported.hostGoal :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.LeafCertificate.goal_holds checked
    model valuation facts

variable {statement initialStep : Form noPrimitives} {preserveStep : Predicate noPrimitives}

/-- The invariant rule with a checked leaf certificate for its initial leaf. The
cited facts hold at `ρ`. The evidence for the leaf must hold at every rigid
environment where the substituted goal holds, so the cited facts, which
constrain only `ρ`, cannot replace the goal. `_bound` records which source leaf
the evidence is attached to; the proof does not need it. -/
public theorem LeafCertificate.sound_initial (leaf : LeafCertificate) (checked : leaf.check = true)
    (certificate : Certificate statement initialStep preserveStep)
    (_bound : leaf.Binds certificate .initial) (I : Temporal.Interpretation V noPrimitives)
    (ρ : RigidEnv V) (facts : ∀ s, ∀ fact ∈ leaf.facts, Formula.holds (proofModel I) ⟨ρ, s⟩ fact)
    (initial : ∀ (ρ' : RigidEnv V) s, Formula.holds (proofModel I) ⟨ρ', s⟩ leaf.imported.hostGoal →
      certificate.init.toStatePred I ρ' s → certificate.invariant.toStatePred I ρ' s)
    (preserve : ∀ s t, certificate.invariant.toStatePred I ρ s →
      (certificate.next.toAction I ρ).bracket (certificate.observation.eval I ρ) s t →
      certificate.primed.toAction I ρ s t)
    (prime : ∀ s t, certificate.primed.toAction I ρ s t → certificate.invariant.toStatePred I ρ t)
    (σ : Behavior (State V)) : (statement.toFormula I ρ).Sat σ :=
  certificate.sound I ρ ⟨fun s => initial ρ s (leaf.goal_holds checked _ _ (facts s)), preserve, prime⟩ σ

/-- The invariant rule with a checked leaf certificate for its preservation
leaf, as `sound_initial`. -/
public theorem LeafCertificate.sound_preserve (leaf : LeafCertificate) (checked : leaf.check = true)
    (certificate : Certificate statement initialStep preserveStep)
    (_bound : leaf.Binds certificate .preserve) (I : Temporal.Interpretation V noPrimitives)
    (ρ : RigidEnv V) (facts : ∀ s, ∀ fact ∈ leaf.facts, Formula.holds (proofModel I) ⟨ρ, s⟩ fact)
    (initial : ∀ s, certificate.init.toStatePred I ρ s → certificate.invariant.toStatePred I ρ s)
    (preserve : ∀ (ρ' : RigidEnv V) s t, Formula.holds (proofModel I) ⟨ρ', s⟩ leaf.imported.hostGoal →
      certificate.invariant.toStatePred I ρ' s →
      (certificate.next.toAction I ρ').bracket (certificate.observation.eval I ρ') s t →
      certificate.primed.toAction I ρ' s t)
    (prime : ∀ s t, certificate.primed.toAction I ρ s t → certificate.invariant.toStatePred I ρ t)
    (σ : Behavior (State V)) : (statement.toFormula I ρ).Sat σ :=
  certificate.sound I ρ ⟨initial, fun s t => preserve ρ s t (leaf.goal_holds checked _ _ (facts s)), prime⟩ σ

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates
