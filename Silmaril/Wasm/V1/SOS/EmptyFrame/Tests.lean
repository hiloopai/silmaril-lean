module

public import Silmaril.Wasm.V1.SOS.EmptyFrame.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.EmptyFrame
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

example {H : Type} (s : Store H) (f g : Frame) :
    run 0 ⟨s, f, [.frame 0 g []]⟩ = (⟨s, f, [.frame 0 g []]⟩, .fuelLimit) := rfl
example {H : Type} (s : Store H) (f g : Frame) :
    run 1 ⟨s, f, [.frame 0 g []]⟩ = (⟨s, f, []⟩, .fuelLimit) := rfl
example {H : Type} (s : Store H) (f g : Frame) :
    run 2 ⟨s, f, [.frame 1 g []]⟩ = (⟨s, f, [.frame 1 g []]⟩, .blocked) := rfl
example {H : Type} (s : Store H) (f : Frame) :
    run 2 ⟨s, f, [.trap]⟩ = (⟨s, f, [.trap]⟩, .outside) := rfl
example {H : Type} (s : Store H) (f : Frame) :
    run 2 ⟨s, f, [.source .return_]⟩ =
      (⟨s, f, [.source .return_]⟩, .outside) := rfl

#print axioms step_iff_native
#print axioms run_sound
#print axioms return_trace
#print axioms blocked_no_step
end Silmaril.Wasm.V1.SOS.EmptyFrame
