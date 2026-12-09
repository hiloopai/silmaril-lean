module

public import Silmaril.Wasm.V1.SOS.NopStart.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NopStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

-- Exact fresh address/frontier, with untouched non-function store regions.
example {H : Type} (s : Store H) :
    ((prepared s).module.funcs, (prepared s).store.funcs.length,
      (prepared s).store.tables, (prepared s).store.memories, (prepared s).store.globals) =
    ([⟨s.funcs.length⟩], s.funcs.length + 1, s.tables, s.memories, s.globals) := by
  simp [prepared, instanceFor]
example {H : Type} (s : Store H) :
    (prepared s).store.funcs[s.funcs.length]? =
      some (.wasm ⟨[], []⟩ (prepared s).module function) := by simp [prepared]

-- Every fuel frontier has its exact residual, including a completed but unobserved return.
example {H : Type} (s : Store H) : run 0 s = (NoStart.initial (prepared s), .fuelLimit) := rfl
example {H : Type} (s : Store H) : run 1 s =
    (⟨(prepared s).store, outer s, [.frame 0 (outer s) [.label 0 [] [.source .nop]]]⟩,
      .fuelLimit) := rfl
example {H : Type} (s : Store H) : run 2 s =
    (⟨(prepared s).store, outer s, [.frame 0 (outer s) [.label 0 [] []]]⟩, .fuelLimit) := rfl
example {H : Type} (s : Store H) : run 3 s =
    (⟨(prepared s).store, outer s, [.frame 0 (outer s) []]⟩, .fuelLimit) := rfl
example {H : Type} (s : Store H) : run 4 s =
    (⟨(prepared s).store, outer s, []⟩, .fuelLimit) := rfl
example {H : Type} (s : Store H) : run 5 s =
    (⟨(prepared s).store, outer s, []⟩, .returned) := rfl

-- The old no-start admission deliberately rejects an actual start module.
example {H : Type} (s : Store H) : NoStart.prepare s sourceModule = .admissionFailure := rfl
-- Preparation failure is still a separate real-native control, not this fixed path's result.
example : NoStart.prepare ({} : Store Unit)
    { memories := [⟨⟨0, none⟩⟩], data := [⟨⟨0⟩, [.intConst .i32 0], ⟨#[1]⟩⟩] } =
      .preparationFailure := rfl
-- Existing blocked, trapped and outside classifications are not recast as start success.
example {H : Type} (s : Store H) (f : Frame) :
    FrameTrap.run 1 ⟨s, f, [.frame 1 f []]⟩ = (⟨s, f, [.frame 1 f []]⟩, .blocked) := rfl
example {H : Type} (s : Store H) (f : Frame) :
    FrameTrap.run 1 ⟨s, f, [.trap]⟩ = (⟨s, f, [.trap]⟩, .trapped) := rfl
example {H : Type} (s : Store H) (f : Frame) :
    FrameTrap.run 1 ⟨s, f, [.source .nop]⟩ = (⟨s, f, [.source .nop]⟩, .outside) := rfl

#print axioms valid
#print axioms prepare_exact
#print axioms initial_eq
#print axioms invoke_step
#print axioms nop_step
#print axioms label_step
#print axioms frame_step
#print axioms trace_prefix
#print axioms run_sound
#print axioms instantiated
#print axioms run_return
end Silmaril.Wasm.V1.SOS.NopStart
