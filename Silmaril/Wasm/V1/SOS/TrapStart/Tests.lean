module

public import Silmaril.Wasm.V1.SOS.TrapStart.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.TrapStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open NopFamily (StepsN)

example {H : Type} (s : Store H) (n : Nat) :
    ((prepared s n).module.funcs, (prepared s n).store.funcs.length,
      (prepared s n).store.tables, (prepared s n).store.memories, (prepared s n).store.globals) =
      ([⟨s.funcs.length⟩], s.funcs.length + 1, s.tables, s.memories, s.globals) := by
  simp [prepared, instanceFor]
example {H : Type} (host : HostSemantics H) (s : Store H) :
    StepsN host 4 (NoStart.initial (prepared s 0)) (config s 0 .done) := trace host s 0
example {H : Type} (host : HostSemantics H) (s : Store H) :
    StepsN host 7 (NoStart.initial (prepared s 3)) (config s 3 .done) := trace host s 3
example : run 0 0 .invoke = (.invoke, .fuelLimit) := rfl
example : run 0 1 .invoke = (.body 0, .fuelLimit) := rfl
example : run 0 2 .invoke = (.labelTrap, .fuelLimit) := rfl
example : run 0 3 .invoke = (.frameTrap, .fuelLimit) := rfl
example : run 0 4 .invoke = (.done, .fuelLimit) := rfl
example : run 0 5 .invoke = (.done, .trapped) := rfl
example : run 3 3 .invoke = (.body 1, .fuelLimit) := rfl
example : run 3 7 .invoke = (.done, .fuelLimit) := rfl
example : run 3 8 .invoke = (.done, .trapped) := rfl
example {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    Instantiation host s (sourceModule n) [] (prepared s n).store (prepared s n).module .trap :=
  (instantiation_iff host s n _ _ .trap).mpr ⟨rfl, rfl, rfl⟩
example {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (after : Store H) (module : ModuleInst) :
    ¬ Instantiation host s (sourceModule n) [] after module (.values []) := by
  intro h
  have he := ((instantiation_iff host s n after module (.values [])).mp h).2.2
  cases he
-- Redundant context wrapping at a real native propagation stage adds no successor.
example {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (config s 3 .labelTrap) (config s 3 .frameTrap) := by
  have h := advance_step host s 3 (p := .labelTrap) rfl
  simpa [config, values] using Step.context h [] []
-- A trapped start is not rejected preparation, and old success outcomes stay distinct.
example {H : Type} (s : Store H) (n : Nat) :
    NoStart.prepare s (sourceModule n) = .admissionFailure := rfl
example : NoStart.prepare ({} : Store Unit)
    { memories := [⟨⟨0, none⟩⟩], data := [⟨⟨0⟩, [.intConst .i32 0], ⟨#[1]⟩⟩] } =
      .preparationFailure := rfl
example : NopFamily.run 3 7 .invoke = (.done, .returned) := rfl
example {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    ¬ Diverges host (NoStart.initial (prepared s n)) := no_divergence host s n .invoke

#print axioms valid
#print axioms prepare_exact
#print axioms unreachable_successor
#print axioms advance_step
#print axioms trace
#print axioms step_iff
#print axioms terminal_iff
#print axioms maximal_length
#print axioms terminal_result
#print axioms no_divergence
#print axioms no_stutter
#print axioms instantiation_iff
#print axioms run_sound
#print axioms run_limit
#print axioms run_trap
end Silmaril.Wasm.V1.SOS.TrapStart
