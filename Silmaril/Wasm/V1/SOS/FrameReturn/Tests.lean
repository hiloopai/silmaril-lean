module

public import Silmaril.Wasm.V1.SOS.FrameReturn.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FrameReturn
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

-- A non-palindromic ordered result, not reversed or treated as a set.
example {H : Type} (s : Store H) (f g : Frame) :
    run 2 ⟨s, f, g, 3, [.int .i32 7, .int .i32 2, .int .i32 9]⟩ =
      (⟨s, f, values [.int .i32 7, .int .i32 2, .int .i32 9]⟩, .returned) := rfl
example {H : Type} (s : Store H) (f g : Frame) :
    run 2 ⟨s, f, g, 0, []⟩ = (⟨s, f, []⟩, .returned) := rfl
example {H : Type} (s : Store H) (f g : Frame) (v : Value) :
    run 0 ⟨s, f, g, 1, [v]⟩ =
      ((⟨s, f, g, 1, [v]⟩ : Entry H).source, .fuelLimit) := rfl
example {H : Type} (s : Store H) (f g : Frame) (v : Value) :
    run 1 ⟨s, f, g, 1, [v]⟩ = (⟨s, f, values [v]⟩, .fuelLimit) := rfl
example {H : Type} (s : Store H) (f g : Frame) :
    run 2 ⟨s, f, g, 1, []⟩ = ((⟨s, f, g, 1, []⟩ : Entry H).source, .blocked) := rfl
example {H : Type} (host : HostSemantics H) (s : Store H) (f g : Frame)
    (v : Value) (d : Config H) :
    ¬ Step host (⟨s, f, g, 2, [v]⟩ : Entry H).source d :=
  missing_no_step host (by change 1 < 2; decide)

-- Excess is outside, NOT native stuck: native frameReturn discards the extra prefix.
example {H : Type} (s : Store H) (f g : Frame) (a b : Value) :
    run 2 ⟨s, f, g, 1, [a, b]⟩ =
      ((⟨s, f, g, 1, [a, b]⟩ : Entry H).source, .outside) := rfl
example {H : Type} (host : HostSemantics H) (s : Store H) (f g : Frame) (a b : Value) :
    Step host (⟨s, f, g, 1, [a, b]⟩ : Entry H).source ⟨s, f, values [b]⟩ :=
  .pure _ _ (.frameReturn 1 g [a] [b] [] rfl)

-- Existing raw-code profile controls stay unchanged.
example {H : Type} (s : Store H) (f g : Frame) :
    FrameTrap.run 2 ⟨s, f, [.frame 0 g []]⟩ = (⟨s, f, []⟩, .returned) := rfl
example {H : Type} (s : Store H) (f g : Frame) :
    FrameTrap.run 2 ⟨s, f, [.frame 1 g []]⟩ = (⟨s, f, [.frame 1 g []]⟩, .blocked) := rfl
example {H : Type} (s : Store H) (f g : Frame) :
    FrameTrap.run 2 ⟨s, f, [.frame 1 g [.trap]]⟩ = (⟨s, f, [.trap]⟩, .trapped) := rfl
example {H : Type} (s : Store H) (f : Frame) :
    FrameTrap.run 1 ⟨s, f, [.source .return_]⟩ =
      (⟨s, f, [.source .return_]⟩, .outside) := rfl

#print axioms step_iff_rule
#print axioms step_iff_native
#print axioms missing_no_step
#print axioms run_sound
#print axioms return_trace
#print axioms residual_no_step
end Silmaril.Wasm.V1.SOS.FrameReturn
