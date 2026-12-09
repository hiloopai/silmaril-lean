module
public import Silmaril.Wasm.V1.SOS.HostTransport.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostTransport
open Silmaril.Wasm.Execution.Core

def word : Silmaril.Wasm.Execution.Runtime.Value := .int .i32 7
def replies (r : NativeResult) : Prop := r = .trap ∨ r = .values [] ∨ r = .values [word]

-- Actual bridge-produced Core Instantiate plus actual target execution and named observation.
example : ∃ c, Instantiate .spec (coreHost (fun r => r = .trap) False) coreStore source [.func 0] c ∧
    Behaviour.traps ∈ behavioursOf .spec (coreHost (fun r => r = .trap) False) c := by
  obtain ⟨c, d, hi, hf, _⟩ := transported_return (fun r => r = .trap) False .trap rfl
  exact ⟨c, hi, mem_behavioursOf hf.1 hf.2⟩

example : behavioursOf .spec (coreHost replies True) entry =
    {Behaviour.traps, Behaviour.returns [], Behaviour.returns [word.toCore], Behaviour.diverges} := by
  ext b
  simp [behaviour_iff, replies, or_and_right, exists_or, or_assoc,
    Silmaril.Wasm.Execution.Runtime.Result.toCore]

-- Divergence really stutters and can coexist with different finite replies.
example : Step .spec (coreHost replies True) parked parked :=
  (parked_step_iff replies True _).mpr (.inr ⟨trivial, rfl⟩)
example : ∃ c, Instantiate .spec (coreHost replies True) coreStore source [.func 0] c ∧
    Diverges .spec (coreHost replies True) c := transported_divergence replies True trivial

-- Direct imported void start does NOT filter a non-void raw reply through a void frame.
example : ∃ d, Entry.Finishes .spec (coreHost (fun r => r = .values [word]) False) entry d
    (.values [word.toCore]) := by
  apply (result_iff _ _ _).mpr
  exact ⟨.values [word], rfl, rfl⟩
example : V1.Execution.Instantiation (runtimeHost (fun r => r = .values [word]) False)
    nativeStore HostStart.sourceModule [.func ⟨0⟩] nativeStore (HostStart.instanceFor ⟨0⟩) (.values [word]) := by
  apply (native_result_iff _ _ _).mp
  exact (result_iff _ _ _).mpr ⟨.values [word], rfl, rfl⟩

-- No response: genuine admission still holds, parked call is blocked, no finite/infinite observation.
example : Instantiate .spec (coreHost (fun _ => False) False) coreStore source [.func 0] entry := exists_entry _
example : ∀ d, ¬ Step .spec (coreHost (fun _ => False) False) parked d :=
  (blocked_iff _ _).mpr ⟨fun _ => id, id⟩
example : behavioursOf .spec (coreHost (fun _ => False) False) entry = ∅ := by
  ext b
  simp [behaviour_iff]
example : ¬ Diverges .spec (coreHost (fun _ => False) False) entry := by rw [divergence_iff]; exact id

-- Exact policy excludes foreign reference values/exceptions, not merely numeric nonempty values.
example (a : Nat) : (Behaviour.returns [.ref (.func a)]) ∉
    behavioursOf .spec (coreHost replies True) entry := by
  rw [behaviour_iff]
  simp [replies, or_and_right, exists_or, Silmaril.Wasm.Execution.Runtime.Result.toCore,
    Silmaril.Wasm.Execution.Runtime.Value.toCore, word]
example (a : Nat) : (Behaviour.throws a : Behaviour Val) ∉
    behavioursOf .spec (coreHost replies True) entry := by
  rw [behaviour_iff]
  simp [replies, or_and_right, exists_or, Silmaril.Wasm.Execution.Runtime.Result.toCore]

-- A destructive empty-store reply violates the adapter contract on this allocated host store.
example (target : HostSemantics Unit) : ¬ Silmaril.Wasm.Lime1.Execution.HostCompatible
    (fun _ _ _ out => out = .returned {} .trap) target := by
  intro hc
  have hp := hc.1 () limeStore [] {} .trap rfl bounds.storeWF
  obtain ⟨fi, hf, _⟩ := hp.2 0 (.host ⟨[], []⟩ ()) rfl
  cases hf

-- All actual admitted entries, no target path/termination premise.
example {c : Config Unit} (h : Instantiate .spec (coreHost replies True) coreStore source [.func 0] c) :
    behavioursOf .spec (coreHost replies True) c =
      {b | (∃ r, replies r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ True)} :=
  instantiated_behaviours replies True h

#print axioms core_return_iff
#print axioms core_diverged_iff
#print axioms lime_compatible
#print axioms core_compatible
#print axioms bounds
#print axioms allocation
#print axioms exists_entry
#print axioms instantiate_inv
#print axioms parked_step_iff
#print axioms result_iff
#print axioms divergence_iff
#print axioms behaviour_iff
#print axioms instantiated_behaviours
#print axioms transported_return
#print axioms transported_divergence
#print axioms native_result_iff
#print axioms native_divergence_iff
#print axioms blocked_iff
end Silmaril.Wasm.V1.SOS.HostTransport
