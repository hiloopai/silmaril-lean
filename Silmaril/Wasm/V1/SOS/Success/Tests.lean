module
public import Silmaril.Wasm.V1.SOS.Success.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Success
open Silmaril.Wasm.Execution.Core

example : Instantiate .spec Reflection.targetHost ({} : Store Unit) (source 0) [] (entry Unit 0) := exists_entry Unit 0
example : Instantiate .spec Reflection.targetHost ({} : Store Unit) (source 4) [] (entry Unit 4) := exists_entry Unit 4
example : behavioursOf .spec Reflection.targetHost (entry Unit 0) = {Behaviour.returns []} := behaviours_eq Unit 0
example : behavioursOf .spec Reflection.targetHost (entry Unit 4) = {Behaviour.returns []} := behaviours_eq Unit 4
example : Entry.Finishes .spec Reflection.targetHost (entry Unit 4) (config Unit 4 .done) (.values []) := trace Unit 4
example : ¬ Diverges .spec Reflection.targetHost (entry Unit 4) := no_divergence Unit 4 .start
example : (Behaviour.traps : Behaviour Val) ∉ behavioursOf .spec Reflection.targetHost (entry Unit 0) := by
  rw [behaviour_iff]; simp [observation]
example : (Behaviour.diverges : Behaviour Val) ∉ behavioursOf .spec Reflection.targetHost (entry Unit 4) := by
  rw [behaviour_iff]; simp [observation]
example (a : Nat) : (Behaviour.throws a : Behaviour Val) ∉
    behavioursOf .spec Reflection.targetHost (entry Unit 4) := by rw [behaviour_iff]; simp [observation]
example (vs : List Val) : (Behaviour.returns vs) ∈
    behavioursOf .spec Reflection.targetHost (entry Unit 4) ↔ vs = [] := by rw [behaviour_iff]; simp [observation]

-- Both success cleanups are actual reductions, not reflexive result observations.
example : Step .spec Reflection.targetHost (config Unit 0 (.body 0)) (config Unit 0 .frameDone) :=
  .ctxtFrame (.labelVals (vs := []))
example : Step .spec Reflection.targetHost (config Unit 0 .frameDone) (config Unit 0 .done) := .frameVals (vs := []) rfl
example : ¬ Step .spec Reflection.targetHost (config Unit 0 .done) (config Unit 0 .done) :=
  Silmaril.Wasm.SingleThreaded.Det.not_step_vals (W := [])
example : nativeResult.toCore = coreResult ∧ coreResult.toAdmin = [] ∧
    coreResult.toBehaviour = (Behaviour.returns [] : Behaviour Val) := representations

-- All entries, with neither execution nor termination supplied as a premise.
example {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) :
    behavioursOf .spec Reflection.targetHost c = {Behaviour.returns []} ∧
      ¬ Diverges .spec Reflection.targetHost c :=
  ⟨instantiated_behaviours h, instantiated_no_divergence h⟩
example {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) :
    V1.Execution.Instantiation Silmaril.Wasm.Execution.Runtime.noHostCalls ({} : V1.Execution.Store H)
      (NopFamily.sourceModule n) [] (NopFamily.prepared ({} : V1.Execution.Store H) n).store
      (NopFamily.prepared ({} : V1.Execution.Store H) n).module nativeResult := by
  apply (instantiated_native_result_iff h nativeResult).mp
  rw [instantiate_inv h]
  exact ⟨_, trace H n⟩

-- Complementary actual trap family and genuine noHost loop are not relabelled success.
example : behavioursOf .spec Reflection.targetHost (Instantiated.entry Unit 4) = {Behaviour.traps} :=
  Instantiated.behaviours_eq Unit 4
example : Diverges .spec Reflection.targetHost
    (loopBr0 ({} : Store Unit) ⟨[], {}⟩ .empty) := loopBr0_diverges rfl
example : NopFamily.run 4 7 .invoke = (.done, .fuelLimit) := NopFamily.run_limit 4
example : NopFamily.run 4 8 .invoke = (.done, .returned) := NopFamily.run_return 4 0

#print axioms representations
#print axioms allocation
#print axioms instantiate_inv
#print axioms exists_entry
#print axioms instantiate_iff
#print axioms descent
#print axioms reachable
#print axioms no_divergence
#print axioms trace
#print axioms result_iff
#print axioms behaviour_iff
#print axioms behaviours_eq
#print axioms instantiated_behaviours
#print axioms instantiated_no_divergence
#print axioms native_result_iff
#print axioms instantiated_native_result_iff
#print axioms Termination.frame_label_inv
#print axioms Termination.framed_nop
end Silmaril.Wasm.V1.SOS.Success
