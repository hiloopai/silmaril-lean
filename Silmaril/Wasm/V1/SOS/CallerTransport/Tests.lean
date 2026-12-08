module
public import Silmaril.Wasm.V1.SOS.CallerTransport.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerTransport
open Silmaril.Wasm.Execution.Core
open HostTransport (NativeResult runtimeHost coreHost)

def word : Silmaril.Wasm.Execution.Runtime.Value := .int .i32 7
def raw : NativeResult := .values [word]
def replies (r : NativeResult) : Prop := r = .trap ∨ r = .values [] ∨ r = raw

example : HostTransport.coreStore.funcs.length = 1 ∧ store.funcs.length = 2 := ⟨rfl, rfl⟩
example : Instantiate .spec (coreHost replies True) HostTransport.coreStore source [.func 0] entry := exists_entry _
example : behavioursOf .spec (coreHost replies True) entry =
    {Behaviour.traps, Behaviour.returns [], Behaviour.diverges} := by
  ext b
  simp [behaviour_iff, replies, raw, CallerStart.VoidResult, or_and_right, exists_or, or_assoc,
    Silmaril.Wasm.Execution.Runtime.Result.toCore]

-- Concrete actual Core path and exact blocked frame: not a guessed trap or success.
example : Steps .spec (coreHost (fun r => r = raw) False) entry (config (.frame raw)) :=
  raw_trace _ _ raw rfl
example : (config (.frame raw)).code = [.frame 0 frame [.plain (.intConst .i32 7)]] := rfl
example : ∀ d, ¬ Step .spec (coreHost (fun r => r = raw) False) (config (.frame raw)) d := by
  apply (frame_terminal_iff _ _ _).mpr
  simp [raw, CallerStart.VoidResult]
example : behavioursOf .spec (coreHost (fun r => r = raw) False) entry = ∅ := by
  ext b
  simp [behaviour_iff, raw, CallerStart.VoidResult]
example : ¬ Diverges .spec (coreHost (fun r => r = raw) False) entry := by rw [divergence_iff]; exact id

-- Genuine earlier native unsupported path blocks too, at the real allocated store.
example : NopFamily.StepsN (runtimeHost (fun r => r = raw) False) 4
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ .invoke)
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult prepared.store raw)) :=
  CallerStart.unsupported_trace _ _ _ ⟨0⟩ () rfl raw ⟨rfl, rfl, rfl⟩
example : FamilyInversion.Terminal (runtimeHost (fun r => r = raw) False)
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult prepared.store raw)) := by
  apply (CallerStart.frame_terminal_iff _ _ _ _ raw).mpr
  simp [raw, CallerStart.VoidResult]

example : (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult prepared.store raw)).toLime.toCore =
    config (.frame raw) := rfl

-- The identical raw policy does RETURN the value for the directly imported start.
example : ∃ d, Entry.Finishes .spec (coreHost (fun r => r = raw) False) HostTransport.entry d raw.toCore :=
  (HostTransport.result_iff _ _ _).mpr ⟨raw, rfl, rfl⟩

-- Absent reply is a DIFFERENT blocked residual, before any returned frame.
example : Instantiate .spec (coreHost (fun _ => False) False) HostTransport.coreStore source [.func 0] entry := exists_entry _
example : ∀ d, ¬ Step .spec (coreHost (fun _ => False) False) (config .host) d :=
  (host_blocked_iff _ _).mpr ⟨fun _ => id, id⟩
example : behavioursOf .spec (coreHost (fun _ => False) False) entry = ∅ := by ext b; simp [behaviour_iff]
example : Step .spec (coreHost replies True) (config .host) (config .host) :=
  (host_step_iff _ _ _).mpr (.inr ⟨trivial, rfl⟩)
example : ∃ c, Instantiate .spec (coreHost replies True) HostTransport.coreStore source [.func 0] c ∧
    Diverges .spec (coreHost replies True) c := transported_divergence _ _ trivial

-- Genuine adapter-produced actual trap result and public named observation.
example : ∃ c, Instantiate .spec (coreHost replies False) HostTransport.coreStore source [.func 0] c ∧
    Behaviour.traps ∈ behavioursOf .spec (coreHost replies False) c := by
  obtain ⟨c, d, hi, hf, _⟩ := transported_return replies False .trap (.inl rfl) trivial
  exact ⟨c, hi, mem_behavioursOf hf.1 hf.2⟩

-- The minimal no-frame-block contract is substantive, but full filtered reflection needs none.
example : ¬ (∀ r, replies r → CallerStart.VoidResult r) := by
  intro h
  have hh := h raw (.inr (.inr rfl))
  simp [raw, CallerStart.VoidResult] at hh
example : ∀ r, (r = .trap ∨ r = .values []) → CallerStart.VoidResult r := by
  intro r h; rcases h with rfl | rfl <;> trivial
example {c : Config Unit} (h : Instantiate .spec (coreHost replies True) HostTransport.coreStore source [.func 0] c) :
    behavioursOf .spec (coreHost replies True) c =
      {b | (∃ r, replies r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ True)} :=
  instantiated_behaviours _ _ h

#print axioms bounds
#print axioms allocation
#print axioms exists_entry
#print axioms instantiate_inv
#print axioms host_step_iff
#print axioms frame_step_iff
#print axioms reachable
#print axioms no_divergence_of_not
#print axioms raw_trace
#print axioms result_iff
#print axioms divergence_iff
#print axioms behaviour_iff
#print axioms instantiated_behaviours
#print axioms transported_return
#print axioms transported_divergence
#print axioms native_result_iff
#print axioms native_divergence_iff
#print axioms frame_terminal_iff
#print axioms host_blocked_iff
#print axioms returns_void_iff
#print axioms no_frame_blocks_iff
#print axioms behaviour_iff_of_void
#print axioms terminal_cases
#print axioms HostTransport.callout_step_iff
#print axioms HostTransport.result_admin_inj
#print axioms HostTransport.runtime_result_inj
#print axioms Termination.frame_label_inv
#print axioms frame_result_exit_generic
end Silmaril.Wasm.V1.SOS.CallerTransport
