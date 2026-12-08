module

public import Silmaril.Wasm.V1.SOS.FrameTrap.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FrameTrap
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

example {H : Type} (s : Store H) (f g : Frame) (n : Nat) :
    admitted (⟨s, f, [.frame n g [.trap]]⟩ : Config H) = true := rfl
example {H : Type} (s : Store H) (f g : Frame) (n : Nat) :
    run 0 ⟨s, f, [.frame n g [.trap]]⟩ =
      (⟨s, f, [.frame n g [.trap]]⟩, .fuelLimit) := rfl
example {H : Type} (s : Store H) (f g : Frame) (n : Nat) :
    run 1 ⟨s, f, [.frame n g [.trap]]⟩ = (⟨s, f, [.trap]⟩, .fuelLimit) := rfl
example {H : Type} (s : Store H) (f g : Frame) :
    run 2 ⟨s, f, [.frame 1 g []]⟩ = (⟨s, f, [.frame 1 g []]⟩, .blocked) := rfl
example {H : Type} (s : Store H) (f g : Frame) :
    run 2 ⟨s, f, [.frame 0 g []]⟩ = (⟨s, f, []⟩, .returned) := rfl
example {H : Type} (s : Store H) (f : Frame) :
    run 1 ⟨s, f, [.trap]⟩ = (⟨s, f, [.trap]⟩, .trapped) := rfl
example {H : Type} (s : Store H) (f : Frame) :
    run 1 ⟨s, f, [.source .return_]⟩ =
      (⟨s, f, [.source .return_]⟩, .outside) := rfl
example {H : Type} (s : Store H) (f g : Frame) :
    run 2 ⟨s, f, [.frame 0 g [.source .return_]]⟩ =
      (⟨s, f, [.frame 0 g [.source .return_]]⟩, .outside) := rfl

#print axioms step_iff_rule
#print axioms step_iff_native
#print axioms run_sound
#print axioms trap_no_step
#print axioms trap_trace
#print axioms trap_steps
#print axioms trapped_iff
end Silmaril.Wasm.V1.SOS.FrameTrap
