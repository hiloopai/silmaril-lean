module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Defs
import Silmaril.Logic.Temporal.TLA.Thms

namespace Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant
open Silmaril.Logic.Temporal.TLA.DataElab Silmaril.Logic.Temporal.TLA.DataElab.Temporal

universe u

variable {V : Type u} {signature : ExternalSignature} {fragment : Fragment}

/-- The lowered statement of a certificate is `Formula.spec … ⇒ □Inv`, with the
remaining `Spec` conjuncts as the liveness part. -/
theorem statement_toFormula {statement initialStep : Form signature fragment}
    {preserveStep : Predicate signature fragment}
    (c : Decomposition statement initialStep preserveStep) (I : Interpretation V signature fragment)
    (ρ : RigidEnv V) :
    statement.toFormula I ρ =
      (Formula.spec (c.init.toStatePred I ρ) (c.next.toAction I ρ) (c.observation.eval I ρ)
        (Form.junctionFormula .conjunction c.live I ρ
          (fun _ => (Operations.base (fragment := fragment) I.data).enum []))).imp
      (.always (.state (c.invariant.toStatePred I ρ))) :=
  (congrArg (fun form : Form signature fragment => form.toFormula I ρ) c.statement_eq).trans rfl

public theorem Decomposition.sound {statement initialStep : Form signature fragment}
    {preserveStep : Predicate signature fragment}
    (c : Decomposition statement initialStep preserveStep) (I : Interpretation V signature fragment)
    (ρ : RigidEnv V) (h : Obligations I ρ c.init c.invariant c.next c.primed c.observation)
    (σ : Behavior (State V)) : (statement.toFormula I ρ).Sat σ := by
  rw [statement_toFormula c I ρ]
  exact (Formula.holds_imp _ _ _ _).mpr
    (Formula.spec_invariant _ h.initial (fun s t hs step => h.prime s t (h.preserve s t hs step)) σ)

end Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant
