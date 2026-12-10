module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Defs
public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Thms
import Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful

open Core Core.Dynamics Preexec CoreAdapter Silmaril.Logic.Smt

/-- Every emitted activation agrees with concrete evaluation of the projected
let spine and selection of the corresponding terminal body path. This checks
path selection, not evaluation of the selected action's operands or effects. -/
theorem concrete_active_iff {a : Type} {allowed : List Sym} {n : Nat}
    {leaf : Path → Core.Action Codec.wireModel a BaseType Sym → Option Leaf}
    {e : Expr Codec.wireModel a BaseType Sym} {deps : DependencyCandidates} {plan : Plan Codec.wireModel a}
    {p : Preexecution (Fin plan.keys.length → Bool)} (h : lower allowed n leaf e deps = some ⟨plan, p⟩) :
    ∃ (guard : PE) (depth : Nat), Lowers (bindings plan.keys) plan.shape.guard guard plan.guard ∧
      ∀ (file : Program) (env : Env) (v : Fin plan.keys.length → Bool) (fuel : Nat), depth ≤ fuel →
        (∀ j : Fin plan.keys.length, env.lookup (plan.keys.get j) = some (boolean (v j))) →
        ∀ i, activeB p v i = true ↔ ∃ side act,
          evalUpdate ∅ fuel file guard env = .ok (boolean side) ∧
          arm leaf (plan.shape.armPath side) (plan.shape.arm side) = some (some act) ∧
          act.id = i ∧ act.guard v = true :=
  Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.concrete_active_iff h

/-- The key inventory and compiled guard come from the input syntax; each
checked action entry is tied to the corresponding terminal source path. -/
theorem plan_of_lower {M : MemoryModel} {a : Type} {allowed : List Sym} {n : Nat}
    {leaf : Path → Core.Action M a BaseType Sym → Option Leaf} {e : Expr M a BaseType Sym}
    {deps : DependencyCandidates} {plan : Plan M a} {p : Preexecution (Fin plan.keys.length → Bool)}
    (h : lower allowed n leaf e deps = some ⟨plan, p⟩) :
    view n [] e = some plan.shape ∧ admit allowed n plan.shape.guard = some ⟨plan.keys, plan.guard⟩ ∧
      ∀ side, arm leaf (plan.shape.armPath side) (plan.shape.arm side) = some (plan.actions side) :=
  Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.prepare_sound
    (Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.lower_sound h).1

open PreexecSmt.FiniteValuations in
/-- A tagged model realizes its decoded assignment in a local Core environment.
This constructs bindings for the projected guard only. It makes no claim that
a particular program execution reaches them. -/
theorem selected_guard_realizes {a : Type} {allowed : List Sym} {n : Nat}
    {leaf : Path → Core.Action Codec.wireModel a BaseType Sym → Option Leaf}
    {e : Expr Codec.wireModel a BaseType Sym} {deps : DependencyCandidates} {plan : Plan Codec.wireModel a}
    {p : Preexecution (Fin plan.keys.length → Bool)} (h : lower allowed n leaf e deps = some ⟨plan, p⟩)
    (m : PreexecSmt.Metadata p) {ρ : Model} (hm : (Selected.script m).Holds ρ) :
    let v := Selected.decodeTags plan.keys.length ρ
    (m.script v).Holds ρ ∧
    ∃ (env : Env) (guard : PE) (depth : Nat), Lowers (bindings plan.keys) plan.shape.guard guard plan.guard ∧
      (∀ i : Fin plan.keys.length, env.lookup (plan.keys.get i) = some (boolean (v i))) ∧
      ∀ (file : Program) (fuel : Nat), depth ≤ fuel →
        evalUpdate ∅ fuel file guard env = .ok (boolean (plan.guard v)) :=
  ⟨((Selected.holds_iff m ρ).mp hm).2, admit_realizes (plan_of_lower h).2.1 _⟩

variable {M : MemoryModel} {a : Type} {plan : Plan M a} {p : Preexecution (Fin plan.keys.length → Bool)}

/-- The exhaustive carrier is compiled with caller-supplied metadata, leaving
base witness and pinned ordinary RC11 checks unchanged. -/
theorem sat_iff (metadata : PreexecSmt.Metadata p) : (script ⟨plan, p⟩ metadata).Sat ↔
    ∃ (v : Fin plan.keys.length → Bool) (w : WitnessSmt.Choices (ids p).length),
      WitnessSmt.Passes (metadata.fixed v) w :=
  PreexecSmt.FiniteValuations.sat_boolDomain_iff metadata

/-- Extract RF selectors and clocks from the very model of the generated script. -/
theorem decode_of_holds (metadata : PreexecSmt.Metadata p) {ρ : Model}
    (h : (script ⟨plan, p⟩ metadata).Holds ρ) :
    ∃ (v : Fin plan.keys.length → Bool) (hr : @WitnessSmt.InRange (ids p).length ρ),
      WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
      WitnessSmt.Passes (metadata.fixed v) (WitnessSmt.decode ρ hr) :=
  Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.decode_of_holds metadata h

/-- At the very valuation selected by same-model decoding, the decoded
witness passes and every activation agrees with concrete guard-path selection
in any local environment realizing that valuation. -/
theorem decode_concrete {a : Type} {allowed : List Sym} {n : Nat}
    {leaf : Path → Core.Action Codec.wireModel a BaseType Sym → Option Leaf}
    {e : Expr Codec.wireModel a BaseType Sym} {deps : DependencyCandidates} {plan : Plan Codec.wireModel a}
    {p : Preexecution (Fin plan.keys.length → Bool)} (h : lower allowed n leaf e deps = some ⟨plan, p⟩)
    (metadata : PreexecSmt.Metadata p) :
    ∃ (guard : PE) (depth : Nat), Lowers (bindings plan.keys) plan.shape.guard guard plan.guard ∧
      ∀ {ρ : Model}, (script ⟨plan, p⟩ metadata).Holds ρ →
        ∃ (v : Fin plan.keys.length → Bool) (hr : @WitnessSmt.InRange (ids p).length ρ),
          WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
          WitnessSmt.Passes (metadata.fixed v) (WitnessSmt.decode ρ hr) ∧
          ∀ (file : Program) (env : Env) (fuel : Nat), depth ≤ fuel →
            (∀ j : Fin plan.keys.length, env.lookup (plan.keys.get j) = some (boolean (v j))) →
            ∀ i, activeB p v i = true ↔ ∃ side act,
              evalUpdate ∅ fuel file guard env = .ok (boolean side) ∧
              arm leaf (plan.shape.armPath side) (plan.shape.arm side) = some (some act) ∧
              act.id = i ∧ act.guard v = true :=
  Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.decode_concrete h metadata

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful
