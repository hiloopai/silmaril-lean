module

public import Silmaril.Wasm.V1.SOS.EmptyFrame.Defs
import Silmaril.Proofs.Wasm.V1.SOS.EmptyFrame

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.EmptyFrame
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

/-- Executable success iff an independent rule derivation, with exact successor. -/
theorem step_iff_rule {H : Type} {c d : Config H} :
    step c = .next d ↔ Rule c d := Proofs.step_rule

/-- Native completeness is restricted to the explicit syntactic admission check.
No store well-formedness or host compatibility hypotheses are needed: this
slice neither accesses the store nor calls the host. -/
theorem step_iff_native {H : Type} (host : HostSemantics H) {c d : Config H}
    (ha : admitted c = true) : step c = .next d ↔ Step host c d :=
  ⟨fun h => Proofs.rule_native host (step_iff_rule.mp h),
   fun h => step_iff_rule.mpr (Proofs.native_rule ha h)⟩

/-- Every bounded execution supplies a finite native trace to its exact residual,
including zero-fuel and out-of-slice stops. This does not assert termination or
reflect arbitrary native runs. -/
theorem run_sound {H : Type} (host : HostSemantics H) (fuel : Nat) (c : Config H) :
    Steps host c (run fuel c).1 := Proofs.run_sound host fuel c

/-- Returning a void frame takes one reduction and one further observation. -/
theorem return_trace {H : Type} (s : Store H) (outer inner : Frame) (fuel : Nat) :
    run (fuel + 2) ⟨s, outer, [.frame 0 inner []]⟩ = (⟨s, outer, []⟩, .returned) := rfl

/-- A result-arity mismatch is native stuckness, not a trap. -/
theorem blocked_no_step {H : Type} (host : HostSemantics H) (s : Store H)
    (outer inner : Frame) (n : Nat) (d : Config H) :
    ¬ Step host ⟨s, outer, [.frame (n + 1) inner []]⟩ d :=
  fun h => Nat.noConfusion (Proofs.native_frame h).1

end Silmaril.Wasm.V1.SOS.EmptyFrame
