module
public import Silmaril.Wasm.V1.SOS.Instantiated.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Instantiated
open Silmaril.Wasm.Execution.Core

example : Instantiate .spec Reflection.targetHost ({} : Store Unit) (source 0) [] (entry Unit 0) :=
  exists_entry Unit 0
example : Instantiate .spec Reflection.targetHost ({} : Store Unit) (source 4) [] (entry Unit 4) :=
  exists_entry Unit 4
example : behavioursOf .spec Reflection.targetHost (entry Unit 0) = {Behaviour.traps} := behaviours_eq Unit 0
example : behavioursOf .spec Reflection.targetHost (entry Unit 4) = {Behaviour.traps} := behaviours_eq Unit 4
example : Step .spec Reflection.targetHost (entry Unit 4) (Reflection.entry Unit 4) := entry_step Unit 4

-- Full instantiated/mapped entry equality would be FALSE: singleton call versus two-item invocation.
example (H : Type) (n : Nat) : entry H n ≠ Reflection.entry H n := by
  intro h
  have hc : (1 : Nat) = 2 := congrArg (fun c : Config H => c.code.length) h
  omega
example (H : Type) (n : Nat) : (entry H n).store = (Reflection.entry H n).store := rfl
example (H : Type) (n : Nat) : (entry H n).frame = (Reflection.entry H n).frame := rfl

-- This universal result uses no target execution or termination hypothesis.
example {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) :
    c = entry H n ∧ behavioursOf .spec Reflection.targetHost c = {Behaviour.traps} ∧
      ¬ Diverges .spec Reflection.targetHost c :=
  ⟨instantiate_inv h, instantiated_behaviours h, instantiated_no_divergence h⟩

example (n : Nat) : ∃ c d : Config Unit,
    Instantiate .spec Reflection.targetHost {} (source n) [] c ∧
    Entry.Finishes .spec Reflection.targetHost c d .trap ∧
    behavioursOf .spec Reflection.targetHost c = {Behaviour.traps} := by
  obtain ⟨d, hd⟩ := Reflection.trap_run Unit n
  exact ⟨entry Unit n, d, exists_entry Unit n,
    (finishes_iff Unit n d .trap).mpr hd, behaviours_eq Unit n⟩

example {c : Config Unit} (h : Instantiate .spec Reflection.targetHost {} (source 4) [] c) :
    (Behaviour.diverges : Behaviour Val) ∉ behavioursOf .spec Reflection.targetHost c := by
  rw [instantiated_behaviours h]; simp
example (vs : List Val) : (Behaviour.returns vs) ∉
    behavioursOf .spec Reflection.targetHost (entry Unit 0) := by rw [behaviour_iff]; simp
example (a : Nat) : (Behaviour.throws a : Behaviour Val) ∉
    behavioursOf .spec Reflection.targetHost (entry Unit 4) := by rw [behaviour_iff]; simp

-- The independently selected old bridge witness is covered, not identified by assumption.
example (n : Nat) : ∃ c : Config Unit,
    Instantiate .spec Reflection.targetHost {} (source n) [] c ∧
    behavioursOf .spec Reflection.targetHost c = {Behaviour.traps} := by
  obtain ⟨c, d, hi, _⟩ := Transport.core_instantiation Transport.nohost_lime
    (Transport.nohost_core Reflection.targetHost) n
  exact ⟨c, hi, instantiated_behaviours hi⟩

#print axioms allocation
#print axioms instantiate_inv
#print axioms exists_entry
#print axioms instantiate_iff
#print axioms entry_step
#print axioms successor
#print axioms finishes_iff
#print axioms no_divergence
#print axioms behaviour_iff
#print axioms behaviours_eq
#print axioms instantiated_behaviours
#print axioms instantiated_no_divergence
end Silmaril.Wasm.V1.SOS.Instantiated
