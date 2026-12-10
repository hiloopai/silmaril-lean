module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized

open Core Core.Dynamics Preexec PreexecCat Silmaril.Logic.Smt PreexecSmt.FiniteValuations

variable {a : Type} (p : Profile a)

/-- The parameter projection and strict scoped occurrence generator return
this exact carrier. In particular, the load at path `[0]` has ID 2. -/
theorem generation :
    ScalarParamInit.generate (parameter p.binder) p.input (bindings [p.flag]) p.source.expr deps =
      some p.generated :=
  Proofs.generation p

/-- Both spans pass the location equations on the generated event kinds. -/
theorem located (z : Int) :
    PreexecSmt.Located.metadata (p.generated.event (fun _ => 0)) p.spans (p.metadata z).value =
      some (p.metadata z) :=
  Proofs.located p z

/-- The supplied Boolean and the parameter pointer share one constructed
environment. The guard and symbol operand evaluate there. The lexical trace
visits only the selected arm and makes no memory-transition claim. -/
theorem sourceFacts (file : Program) (fuel : Nat) {b : Bool} {ρ : Model}
    (ht : ρ (Selected.tagName 0) = .bool b) : SourceFacts p file (fuel + 1) b ρ :=
  Proofs.sourceFacts p file fuel ht

/-- Construct a tagged model decoding to the initializer selector and
clocks 0 and 1. The active case uses the specified parameter integer. -/
theorem witness (z : Int) (b : Bool) (h : b = true → z = p.input.specifiedInteger) :
    ∃ ρ, p.atInput z b ρ ∧ ∃ hr : @WitnessSmt.InRange 2 ρ, WitnessSmt.decode ρ hr = choices :=
  Proofs.witness p z b h

/-- Every matching model gives the same guarded RF relation and a consistent
ordinary RC11 report. Its positive ordinary clock need not equal 1. -/
theorem outcome {z : Int} {b : Bool} {ρ : Model} (h : p.atInput z b ρ) :
    ∃ hr : @WitnessSmt.InRange 2 ρ, Outcome p z b ρ (WitnessSmt.decode ρ hr) :=
  Proofs.outcome p h

/-- Exact per-input satisfiability. The inactive arm imposes no condition
on the candidate read observation. The ambient Boolean is supplied separately. -/
theorem sat_iff (z : Int) (b : Bool) :
    (∃ ρ, p.atInput z b ρ) ↔ (b = true → z = p.input.specifiedInteger) :=
  Proofs.sat_iff p z b

/-- At the initializer integer one model simultaneously realizes the
true Core trace and decodes to the passing two-event witness. -/
theorem active_witness (file : Program) (fuel : Nat) :
    ∃ ρ, p.atInput p.input.specifiedInteger true ρ ∧ SourceFacts p file (fuel + 1) true ρ ∧
      ∃ hr : @WitnessSmt.InRange 2 ρ, WitnessSmt.decode ρ hr = choices ∧
        Outcome p p.input.specifiedInteger true ρ (WitnessSmt.decode ρ hr) :=
  Proofs.active_witness p file fuel

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized
