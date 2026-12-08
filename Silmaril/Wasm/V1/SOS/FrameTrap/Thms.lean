module

public import Silmaril.Wasm.V1.SOS.FrameTrap.Defs
import Silmaril.Proofs.Wasm.V1.SOS.FrameTrap

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FrameTrap
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

/-- Exact independent rule correspondence, with no admission required for soundness. -/
theorem step_iff_rule {H : Type} {c d : Config H} :
    step c = .next d ↔ Rule c d := Proofs.step_rule

/-- Native completeness only for admitted empty frames, trapped frames and terminals.
All host relations and stores are allowed: this slice performs no store or host operation. -/
theorem step_iff_native {H : Type} (host : HostSemantics H) {c d : Config H}
    (ha : admitted c = true) : step c = .next d ↔ Step host c d :=
  ⟨fun h => Proofs.rule_native host (step_iff_rule.mp h),
   fun h => step_iff_rule.mpr (Proofs.native_rule ha h)⟩

/-- A positive-attempt trap observation is exactly a top-level singleton trap. -/
theorem trapped_iff {H : Type} (c : Config H) :
    step c = .trapped ↔ c.code = [.trap] := Proofs.trapped_iff c

/-- Finite native trace to exact residual, also on out-of-slice or fuel stops. -/
theorem run_sound {H : Type} (host : HostSemantics H) (fuel : Nat) (c : Config H) :
    Steps host c (run fuel c).1 := Proofs.run_sound host fuel c

/-- Native top-level traps cannot step; this is not an out-of-slice diagnostic. -/
theorem trap_no_step {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {d : Config H} : ¬ Step host ⟨s, f, [.trap]⟩ d := fun h => Proofs.no_trap h rfl

/-- Propagation preserves store and outer frame, drops the inner frame, and observes trap. -/
theorem trap_trace {H : Type} (s : Store H) (outer inner : Frame) (n fuel : Nat) :
    run (fuel + 2) ⟨s, outer, [.frame n inner [.trap]]⟩ =
      (⟨s, outer, [.trap]⟩, .trapped) := rfl

/-- Explicit native finite-trace witness for propagation; no run reflection claimed. -/
theorem trap_steps {H : Type} (host : HostSemantics H) (s : Store H)
    (outer inner : Frame) (n : Nat) :
    Steps host ⟨s, outer, [.frame n inner [.trap]]⟩ ⟨s, outer, [.trap]⟩ :=
  (Proofs.rule_native host (.trap s outer inner n)).steps

end Silmaril.Wasm.V1.SOS.FrameTrap
