module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant

open DataElab DataElab.Temporal

universe u

variable {V : Type u} {signature : ExternalSignature} {fragment : Fragment}
    {statement initialStep : Form signature fragment} {preserveStep : Predicate signature fragment}

/-- The generic invariant rule over a decomposed source proof: when the two step
obligations and the `Inv'` transport hold, the lowered statement `Spec => []Inv`
holds in every behavior. It reuses `Formula.spec_invariant`. -/
public theorem Decomposition.sound (c : Decomposition statement initialStep preserveStep)
    (I : Interpretation V signature fragment) (ρ : RigidEnv V)
    (h : Obligations I ρ c.init c.invariant c.next c.primed c.observation)
    (σ : Behavior (State V)) : (statement.toFormula I ρ).Sat σ :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Decomposition.sound c I ρ h σ

/-- A certificate, whose leaves are all admitted, transports its supplied
obligations to the lowered statement by the same rule. -/
public theorem Certificate.sound (c : Certificate statement initialStep preserveStep)
    (I : Interpretation V signature fragment) (ρ : RigidEnv V)
    (h : Obligations I ρ c.init c.invariant c.next c.primed c.observation)
    (σ : Behavior (State V)) : (statement.toFormula I ρ).Sat σ :=
  c.toDecomposition.sound I ρ h σ

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant
