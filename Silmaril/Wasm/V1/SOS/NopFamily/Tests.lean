module

public import Silmaril.Wasm.V1.SOS.NopFamily.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NopFamily
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

example : sourceModule 1 = NopStart.sourceModule := rfl
example {H : Type} (s : Store H) : prepared s 1 = NopStart.prepared s := rfl
example {H : Type} (s : Store H) (n : Nat) :
    ((prepared s n).module.funcs, (prepared s n).store.funcs.length,
      (prepared s n).store.tables, (prepared s n).store.memories, (prepared s n).store.globals) =
      ([⟨s.funcs.length⟩], s.funcs.length + 1, s.tables, s.memories, s.globals) := by
  simp [prepared, instanceFor]
example {H : Type} (s : Store H) (n : Nat) :
    (prepared s n).store.funcs[s.funcs.length]? =
      some (.wasm ⟨[], []⟩ (prepared s n).module (function n)) := by simp [prepared]
example {H : Type} (host : HostSemantics H) (s : Store H) :
    StepsN host 3 (NoStart.initial (prepared s 0)) (config s 0 .done) := trace host s 0
example {H : Type} (host : HostSemantics H) (s : Store H) :
    StepsN host 8 (NoStart.initial (prepared s 5)) (config s 5 .done) := trace host s 5
example : run 0 3 .invoke = (.done, .fuelLimit) := rfl
example : run 0 4 .invoke = (.done, .returned) := rfl
example : run 1 4 .invoke = (.done, .fuelLimit) := rfl
example : run 1 5 .invoke = (.done, .returned) := rfl
example : run 5 0 .invoke = (.invoke, .fuelLimit) := rfl
example : run 5 3 .invoke = (.body 3, .fuelLimit) := rfl
example : run 5 7 .invoke = (.frame, .fuelLimit) := rfl
example : run 5 8 .invoke = (.done, .fuelLimit) := rfl
example : run 5 9 .invoke = (.done, .returned) := rfl
-- Tail composition does not silently turn an arbitrary residual into successful return.
example {H : Type} (host : HostSemantics H) (s : Store H) (f : Frame) :
    StepsN host 3 ⟨s, f, expression (List.replicate 3 .nop) ++ [.trap]⟩ ⟨s, f, [.trap]⟩ :=
  nops host s f [.trap] 3
example {H : Type} (s : Store H) (n : Nat) :
    NoStart.prepare s (sourceModule n) = .admissionFailure := rfl
example : NoStart.prepare ({} : Store Unit)
    { memories := [⟨⟨0, none⟩⟩], data := [⟨⟨0⟩, [.intConst .i32 0], ⟨#[1]⟩⟩] } =
      .preparationFailure := rfl
example {H : Type} (s : Store H) (f : Frame) :
    FrameTrap.run 1 ⟨s, f, [.trap]⟩ = (⟨s, f, [.trap]⟩, .trapped) := rfl

#print axioms StepsN.erase
#print axioms StepsN.trans
#print axioms StepsN.map
#print axioms nops
#print axioms valid
#print axioms prepare_exact
#print axioms advance_step
#print axioms trace
#print axioms run_sound
#print axioms run_prefix
#print axioms run_limit
#print axioms run_return
#print axioms instantiated
end Silmaril.Wasm.V1.SOS.NopFamily
