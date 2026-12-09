module
public import Silmaril.Wasm.V1.SOS.NativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NativeDivergence
import Silmaril.Proofs.Wasm.V1.SOS.NativeDivergenceObservations
import Silmaril.Proofs.Wasm.V1.SOS.NativeDivergenceInstances
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeDivergence.Proofs
open CallNative Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

theorem runtime_divergence_iff (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) :
    InstantiationDiverges (runtimeHost reply D) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] ↔
    CallDivergence.ReachedD (CallNative.coreReplies reply) (fun s => D s.globals.length) n :=
  divergence_iff (CallDivergence.updatingD_adequate (fun s => reply s.globals.length) _ n)
    (CallSequence.updating_lookup (fun s => reply s.globals.length) n)
    (CallDivergence.updatingD_divergence (fun s => reply s.globals.length) _ n)
    (runtime_reply_lift reply D n) (runtime_D_lift reply D n) (runtime_lookup reply D n)
    (runtime_compatible reply D) (core_compatible reply D)

theorem runtime_observations (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSequence.prepared n))) =
    Silmaril.Wasm.Execution.Core.behavioursOf .spec (coreHost reply D) (CallSequence.entry n) :=
  observations (CallDivergence.updatingD_adequate (fun s => reply s.globals.length) _ n)
    (CallSequence.updating_lookup (fun s => reply s.globals.length) n)
    (CallDivergence.updatingD_divergence (fun s => reply s.globals.length) _ n)
    (runtime_reply_lift reply D n) (runtime_D_lift reply D n) (runtime_lookup reply D n)
    (runtime_compatible reply D) (core_compatible reply D)

theorem runtime_behaviour_cases (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSequence.prepared n)) ↔
      ((∃ t, CallSequence.Outcome (CallNative.coreReplies reply) n t .trap) ∧ b = .traps) ∨
      ((∃ t, CallSequence.Outcome (CallNative.coreReplies reply) n t (.values [])) ∧ b = .returns []) ∨
      (CallDivergence.ReachedD (CallNative.coreReplies reply) (fun s => D s.globals.length) n ∧ b = .diverges) :=
  native_behaviour_cases (CallDivergence.updatingD_adequate (fun s => reply s.globals.length) _ n)
    (CallSequence.updating_lookup (fun s => reply s.globals.length) n)
    (CallDivergence.updatingD_divergence (fun s => reply s.globals.length) _ n)
    (runtime_reply_lift reply D n) (runtime_D_lift reply D n) (runtime_lookup reply D n)
    (runtime_compatible reply D) (core_compatible reply D) b

theorem count_success (D : Nat → Prop) (n : Nat) :
    Instantiation (runtimeHost CallNative.emptyReply D) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      ((CallNative.bump^[n]) (CallSequence.prepared n).store) (CallSequence.prepared n).module (.values []) :=
  instantiate_of_outcome (runtime_lookup CallNative.emptyReply D n)
    (.values (runtime_history_include _ D (CallNative.count_history n))) rfl

theorem third_empty_divergence : InstantiationDiverges (runtimeHost CallNative.emptyReply (fun k => k = 2))
    HostTransport.nativeStore (CallSequence.sourceModule 3) [.func ⟨0⟩] := by
  have hp : History (runtimeHost CallNative.emptyReply (fun k => k = 2)) 3 1 []
      (CallNative.bump (CallNative.bump (CallSequence.prepared 3).store)) :=
    runtime_history_include _ _ (CallNative.count_segment 2 1 [] (CallSequence.prepared 3).store)
  exact native_of_reached (runtime_lookup _ _ 3) ⟨0, [], _, hp, .inr ⟨rfl, rfl, rfl⟩⟩

theorem third_word_divergence : InstantiationDiverges (runtimeHost CallNative.wordReply (fun k => k = 2))
    HostTransport.nativeStore (CallSequence.sourceModule 3) [.func ⟨0⟩] := by
  have h₁ : History (runtimeHost CallNative.wordReply (fun k => k = 2)) 3 2 [.int .i32 7] (CallNative.bump (CallSequence.prepared 3).store) :=
    .values .initial (.inl ⟨rfl, rfl⟩)
  have h₂ : History (runtimeHost CallNative.wordReply (fun k => k = 2)) 3 1 [.int .i32 7, .int .i32 8] (CallNative.bump (CallNative.bump (CallSequence.prepared 3).store)) :=
    .values h₁ (.inl ⟨rfl, rfl⟩)
  exact native_of_reached (runtime_lookup _ _ 3) ⟨0, _, _, h₂, .inr ⟨rfl, rfl, rfl⟩⟩

theorem final_D_no_divergence (n : Nat) : ¬ InstantiationDiverges
    (runtimeHost CallNative.emptyReply (fun k => k = n)) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] := by
  rw [runtime_divergence_iff]
  exact CallDivergence.final_only_unreached (fun _ => .values []) n

theorem post_trap_no_divergence (n : Nat) : ¬ InstantiationDiverges
    (runtimeHost CallNative.thirdTrapReply (fun k => k = 3)) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] := by
  rw [runtime_divergence_iff]
  exact CallDivergence.fourth_after_trap_unreached n

theorem third_trap_success (D : Nat → Prop) (k : Nat) :
    Instantiation (runtimeHost CallNative.thirdTrapReply D) HostTransport.nativeStore (CallSequence.sourceModule (k+3)) [.func ⟨0⟩]
      (CallNative.bump (CallNative.bump (CallNative.bump (CallSequence.prepared (k+3)).store))) (CallSequence.prepared (k+3)).module .trap := by
  have h₁ : History (runtimeHost CallNative.thirdTrapReply D) (k+3) (k+2) [.int .i32 7] (CallNative.bump (CallSequence.prepared (k+3)).store) :=
    .values .initial (.inl ⟨rfl, rfl⟩)
  have h₂ : History (runtimeHost CallNative.thirdTrapReply D) (k+3) (k+1) [.int .i32 7, .int .i32 8] (CallNative.bump (CallNative.bump (CallSequence.prepared (k+3)).store)) :=
    .values h₁ (.inl ⟨rfl, rfl⟩)
  exact instantiate_of_outcome (runtime_lookup _ _ _) (.trap h₂ (.inl ⟨rfl, rfl⟩)) trivial
theorem runtime_observation_iff (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSequence.prepared n)) ↔
    Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec (coreHost reply D) (CallSequence.entry n) :=
  observation_iff (CallDivergence.updatingD_adequate (fun s => reply s.globals.length) _ n)
    (CallSequence.updating_lookup (fun s => reply s.globals.length) n)
    (CallDivergence.updatingD_divergence (fun s => reply s.globals.length) _ n)
    (runtime_reply_lift reply D n) (runtime_D_lift reply D n) (runtime_lookup reply D n)
    (runtime_compatible reply D) (core_compatible reply D) b

theorem mixed_observations (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.emptyReply (fun k => k = 2)) (NoStart.initial (CallSequence.prepared 3)) ↔
      b = .returns [] ∨ b = .diverges := by
  rw [runtime_observation_iff]
  change _ ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec
    (CallDivergence.updatingDHost CallSequence.emptyReply (fun s => s.globals.length = 2)) (CallSequence.entry 3) ↔ _
  rw [CallDivergence.empty_behaviours]
  have hr := (runtime_divergence_iff _ _ _).mp third_empty_divergence
  change CallDivergence.ReachedD (CallSequence.updatingReplies CallSequence.emptyReply) (fun s => s.globals.length = 2) 3 at hr
  simp only [hr, and_true]
  cases b <;> simp [Behaviour.map]

theorem final_D_observations (n : Nat) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.emptyReply (fun k => k = n)) (NoStart.initial (CallSequence.prepared n)) ↔
      b = .returns [] := by
  rw [runtime_observation_iff]
  change _ ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec
    (CallDivergence.updatingDHost CallSequence.emptyReply (fun s => s.globals.length = n)) (CallSequence.entry n) ↔ _
  rw [CallDivergence.empty_behaviours]
  have hr := CallDivergence.final_only_unreached (fun _ => Silmaril.Wasm.Execution.Runtime.Result.values []) n
  change ¬ CallDivergence.ReachedD (CallSequence.updatingReplies CallSequence.emptyReply) (fun s => s.globals.length = n) n at hr
  simp only [hr, and_false, or_false]
  cases b <;> simp [Behaviour.map]

theorem post_trap_observations (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.thirdTrapReply (fun k => k = 3)) (NoStart.initial (CallSequence.prepared 4)) ↔
      b = .traps := by
  rw [runtime_observation_iff]
  change _ ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec
    (CallDivergence.updatingDHost CallSequence.thirdTrapReply (fun s => s.globals.length = 3)) (CallSequence.entry 4) ↔ _
  rw [CallDivergence.fourth_trap_observations]
  cases b <;> simp [Behaviour.map]

theorem word_third_observations (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.wordReply (fun k => k = 2)) (NoStart.initial (CallSequence.prepared 3)) ↔
      b = .diverges := by
  rw [runtime_observation_iff]
  change _ ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec
    (CallDivergence.updatingDHost CallSequence.wordReply (fun s => s.globals.length = 2)) (CallSequence.entry 3) ↔ _
  rw [CallDivergence.word_behaviours _ 3 (by decide)]
  have hr := (runtime_divergence_iff _ _ _).mp third_word_divergence
  change CallDivergence.ReachedD (CallSequence.updatingReplies CallSequence.wordReply) (fun s => s.globals.length = 2) 3 at hr
  simp only [hr, and_true]
  cases b <;> simp [Behaviour.map]
end Silmaril.Wasm.V1.SOS.NativeDivergence.Proofs
