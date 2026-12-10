module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Defs
public import Silmaril.Logic.Smt.FiniteGuarded.Staged.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead

open Core Core.Dynamics Preexec CheckedMetadata
open PreexecSmt.FiniteValuations Silmaril.Logic.Smt

variable {a : Type} {s : Source a} {deps : DependencyCandidates} {r : Result Codec.wireModel a}

/-- The checked adapter admits every instance of this source shape. -/
theorem succeeds (s : Source a) (deps : DependencyCandidates) :
    ∃ r, CheckedMetadata.generate [s.input] 0 s.expr deps = some r :=
  Proofs.succeeds s deps

/-- A concrete Boolean binding and a matching Boolean tag suffice, even when
the selected branch has no passing RF witness. Fuel counts pure evaluation. -/
theorem readout (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r)
    (file : Program) (env : Env) (fuel : Nat) {b : Bool} {ρ : Model}
    (he : env.lookup s.input = some (boolean b)) (ht : ρ (Selected.tagName 0) = .bool b) :
    Readout s r file env (fuel + 1) b ρ :=
  Proofs.readout h file env fuel he ht

variable (loc : Cat.Matrix (ids r.generated.preexec).length)
  (val : BaseWitness.ValueFacts (ids r.generated.preexec).length)

/-- The single ordinary thread agrees with the generated empty initial partition. -/
theorem partition (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r) :
    (r.metadata loc val).checkPartition = true :=
  Proofs.partition loc val h

/-- Exact same-model correspondence at the supplied input. Sort checking
excludes the non-Boolean fallback of the tag decoder. -/
theorem holds_iff (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r)
    (file : Program) (env : Env) (fuel : Nat) {b : Bool}
    (he : env.lookup s.input = some (boolean b)) (ρ : Model) :
    AtInput r loc val b ρ ↔
      FiniteGuarded.Staged.Sorted (Selected.tagDecls r.plan.keys.length) ρ ∧
      Readout s r file env (fuel + 1) b ρ ∧
      ∃ hr : @WitnessSmt.InRange (ids r.generated.preexec).length ρ,
        WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
        WitnessSmt.Passes ((r.metadata loc val).fixed (fun _ => b)) (WitnessSmt.decode ρ hr) :=
  Proofs.holds_iff loc val h file env fuel he ρ

/-- Existence in both directions at one input, with the same generated
event forms and supplied location and value facts. -/
theorem sat_iff (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r) (b : Bool) :
    (∃ ρ, AtInput r loc val b ρ) ↔
      ∃ w, WitnessSmt.Passes ((r.metadata loc val).fixed (fun _ => b)) w :=
  Proofs.sat_iff loc val h b

/-- The active load needs a writer. The generator emits only the load,
so the true input has no satisfying model for any supplied facts. -/
theorem no_writer (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r) :
    ¬ ∃ ρ, AtInput r loc val true ρ :=
  Proofs.no_writer loc val h

/-- Without a supplied input, every satisfying model selects the inactive arm
and gives a local environment realizing its exact empty trace. -/
theorem realizes (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r)
    {ρ : Model} (hm : (Selected.script (r.metadata loc val)).Holds ρ) :
    ρ (Selected.tagName 0) = .bool false ∧
    ∃ env : Env, env.lookup s.input = some (boolean false) ∧
      ∀ file fuel, Readout s r file env (fuel + 1) false ρ :=
  Proofs.realizes loc val h hm

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead
