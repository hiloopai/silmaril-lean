module

public import Silmaril.Wasm.V1.SOS.NopStart.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NopStart

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NopStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

theorem valid : Validation.ModuleValid sourceModule := Proofs.valid

/-- The store/instance/start are exact native preparation results, not assumptions. -/
theorem prepare_exact {H : Type} (s : Store H) :
    prepare? s sourceModule [] = some (prepared s) := Proofs.prepare_exact s

/-- Fresh allocation supplies the actual initial start invocation and module frame. -/
theorem initial_eq {H : Type} (s : Store H) :
    NoStart.initial (prepared s) =
      ⟨(prepared s).store, ⟨[], instanceFor s⟩, [.invoke ⟨s.funcs.length⟩]⟩ := rfl

theorem invoke_step {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (state s 0) (state s 1) := Proofs.invoke_step host s

theorem nop_step {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (state s 1) (state s 2) := Proofs.nop_step host s

theorem label_step {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (state s 2) (state s 3) := Proofs.label_step host s

theorem frame_step {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (state s 3) (state s 4) := Proofs.frame_step host s

/-- Every staged residual has a native finite trace from the real entry. -/
theorem trace_prefix {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    Steps host (state s 0) (state s n) := Proofs.trace_prefix host s n

theorem run_sound {H : Type} (host : HostSemantics H) (s : Store H) (fuel : Nat) :
    Steps host (NoStart.initial (prepared s)) (run fuel s).1 := Proofs.run_sound host s fuel

/-- A real successful native Instantiation witness, not outcome reflection. -/
theorem instantiated {H : Type} (host : HostSemantics H) (s : Store H) :
    Instantiation host s sourceModule [] (prepared s).store (prepared s).module
      (.values []) := Proofs.instantiated host s

/-- Four reductions plus observation; a fuel limit is not divergence. -/
theorem run_return {H : Type} (s : Store H) (n : Nat) :
    run (n + 5) s = (⟨(prepared s).store, outer s, []⟩, .returned) := by
  simp [run, state]

end Silmaril.Wasm.V1.SOS.NopStart
