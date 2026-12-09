module

public import Silmaril.Wasm.V1.SOS.FrameReturn.Defs
import Silmaril.Proofs.Wasm.V1.SOS.FrameReturn

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FrameReturn
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

theorem step_iff_rule {H : Type} {e : Entry H} {d : Config H} :
    step e = .next d ↔ Rule e d := Proofs.step_rule

/-- Exact native successor, including the ordered values, entire store and outer frame.
No host/store hypotheses: this step has no host/store operation. Completeness
excludes excess operands, which native return can discard. -/
theorem step_iff_native {H : Type} (host : HostSemantics H) {e : Entry H}
    (ha : admitted e) {d : Config H} : step e = .next d ↔ Step host e.source d :=
  ⟨fun h => Proofs.rule_native host (step_iff_rule.mp h), fun h =>
    let ⟨hn, hd⟩ := Proofs.native ha h
    hd ▸ step_iff_rule.mpr (.returned hn)⟩

/-- Missing operands are native stuckness, not trap or an unsupported-state claim. -/
theorem missing_no_step {H : Type} (host : HostSemantics H) {e : Entry H}
    (hm : e.operands.length < e.arity) {d : Config H} : ¬ Step host e.source d :=
  fun h => (Nat.ne_of_lt hm) (Proofs.native (Nat.le_of_lt hm) h).1

/-- Exact finite native trace at every bound, even outside admission. -/
theorem run_sound {H : Type} (host : HostSemantics H) (fuel : Nat) (e : Entry H) :
    Steps host e.source (run fuel e).1 := Proofs.run_sound host fuel e

/-- One reduction followed by a value-result observation. -/
theorem return_trace {H : Type} (e : Entry H) (ha : e.operands.length = e.arity)
    (fuel : Nat) : run (fuel + 2) e = (e.residual, .returned) := by
  simp [run, step, ha]

/-- The ordered value residual is native terminal. -/
theorem residual_no_step {H : Type} (host : HostSemantics H) (e : Entry H)
    {d : Config H} : ¬ Step host e.residual d := by
  intro h
  have hn := h.firstRedex_ne_none
  exact hn (firstRedex_values e.operands)

end Silmaril.Wasm.V1.SOS.FrameReturn
