module
public import Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergence
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergenceObservations
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergenceInstances
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Proofs
open NativeSchedule Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

theorem runtime_divergence_iff (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) :
    InstantiationDiverges (runtimeHost reply D) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] ↔
    ScheduleDivergence.ReachedD (coreReplies reply) (fun b s => D b s.globals.length) schedule :=
  divergence_iff (ScheduleDivergence.updating_returned (coreReply reply) _ schedule)
    (CallSchedule.updating_lookup (coreReply reply) schedule)
    (ScheduleDivergence.updating_divergence (coreReply reply) _ schedule)
    (runtime_reply_lift reply D schedule) (runtime_D_lift reply D schedule) (runtime_lookup reply D schedule)
    (runtime_compatible reply D) (core_compatible reply D)

theorem runtime_observations (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSchedule.prepared schedule))) =
    Silmaril.Wasm.Execution.Core.behavioursOf .spec (coreHost reply D) (CallSchedule.entry schedule) :=
  observations (ScheduleDivergence.updating_returned (coreReply reply) _ schedule)
    (CallSchedule.updating_lookup (coreReply reply) schedule)
    (ScheduleDivergence.updating_divergence (coreReply reply) _ schedule)
    (runtime_reply_lift reply D schedule) (runtime_D_lift reply D schedule) (runtime_lookup reply D schedule)
    (runtime_compatible reply D) (core_compatible reply D)

theorem runtime_observation_iff (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSchedule.prepared schedule)) ↔
    Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec (coreHost reply D) (CallSchedule.entry schedule) :=
  observation_iff (ScheduleDivergence.updating_returned (coreReply reply) _ schedule)
    (CallSchedule.updating_lookup (coreReply reply) schedule)
    (ScheduleDivergence.updating_divergence (coreReply reply) _ schedule)
    (runtime_reply_lift reply D schedule) (runtime_D_lift reply D schedule) (runtime_lookup reply D schedule)
    (runtime_compatible reply D) (core_compatible reply D) b

theorem count_success (D : Bool → Nat → Prop) (schedule : List Bool) :
    Instantiation (runtimeHost emptyReply D) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      (schedule.foldl (fun s b => bump b s) (CallSchedule.prepared schedule).store) (CallSchedule.prepared schedule).module (.values []) :=
  instantiate_of_outcome (runtime_lookup emptyReply D schedule)
    (.values (runtime_history_include _ D (NativeSchedule.count_history schedule))) rfl

theorem mixed_word_history (D : Bool → Nat → Prop) :
    History (runtimeHost wordReply D) CallSchedule.mixed [true, false] [.int .i32 7]
      (bump false (CallSchedule.prepared CallSchedule.mixed).store) := .values .initial (.inl ⟨rfl, rfl⟩)

theorem mixed_word_pending (D : Bool → Nat → Prop) :
    Steps (runtimeHost wordReply D) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed))
      (parked true [false] [.int .i32 7] (bump false (CallSchedule.prepared CallSchedule.mixed).store)) :=
  pending_prefix (runtime_lookup wordReply D CallSchedule.mixed) (mixed_word_history D)

theorem mixed_word_divergence : InstantiationDiverges (runtimeHost wordReply rightAtOne)
    CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] :=
  native_of_reached (runtime_lookup _ _ _) ⟨true, [false], [.int .i32 7], _, mixed_word_history _, .inr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem mixed_word_observations :
    V1.Execution.behavioursOf (runtimeHost wordReply rightAtOne) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.diverges} := by
  ext b
  rw [runtime_observation_iff]
  change Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec
    (ScheduleDivergence.updatingDHost CallSchedule.wordReply ScheduleDivergence.rightAtOne) (CallSchedule.entry CallSchedule.mixed) ↔ _
  rw [ScheduleDivergence.mixed_word_observations]
  cases b <;> simp [Behaviour.map]

theorem wrong_token_enabled :
    runtimeHost wordReply leftAtOne false (bump false (CallSchedule.prepared CallSchedule.mixed).store) [] .diverged ∧
    ¬ runtimeHost wordReply leftAtOne true (bump false (CallSchedule.prepared CallSchedule.mixed).store) [] .diverged := by
  constructor
  · exact .inr ⟨rfl, rfl, rfl, rfl⟩
  · rintro (⟨_, he⟩ | ⟨_, _, hd⟩)
    · cases he
    · exact Bool.noConfusion hd.1

theorem wrong_token_self_step :
    Step (runtimeHost wordReply leftAtOne)
      (parked false [false] [.int .i32 7] (bump false (CallSchedule.prepared CallSchedule.mixed).store))
      (parked false [false] [.int .i32 7] (bump false (CallSchedule.prepared CallSchedule.mixed).store)) :=
  host_divergence_step false _ _ _ rfl wrong_token_enabled.1

theorem wrong_token_no_divergence : ¬ InstantiationDiverges (runtimeHost wordReply leftAtOne)
    CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] := by
  rw [runtime_divergence_iff]
  exact ScheduleDivergence.wrong_token_no_reached (coreReply wordReply)

theorem wrong_token_observations :
    V1.Execution.behavioursOf (runtimeHost wordReply leftAtOne) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = ∅ := by
  ext b
  rw [runtime_observation_iff]
  change Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec
    (ScheduleDivergence.updatingDHost CallSchedule.wordReply ScheduleDivergence.leftAtOne) (CallSchedule.entry CallSchedule.mixed) ↔ _
  rw [ScheduleDivergence.wrong_token_observations]
  simp

theorem mixed_success_and_divergence :
    Instantiation (runtimeHost emptyReply rightAtOne) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
      (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store) (CallSchedule.prepared CallSchedule.mixed).module (.values []) ∧
    InstantiationDiverges (runtimeHost emptyReply rightAtOne) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] := by
  refine ⟨count_success _ _, ?_⟩
  have hp : History (runtimeHost emptyReply rightAtOne) CallSchedule.mixed [true, false] []
      (bump false (CallSchedule.prepared CallSchedule.mixed).store) := .values .initial (.inl ⟨rfl, rfl⟩)
  exact native_of_reached (runtime_lookup _ _ _) ⟨true, [false], [], _, hp, .inr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem mixed_success_observations :
    V1.Execution.behavioursOf (runtimeHost emptyReply rightAtOne) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.returns [], .diverges} := by
  ext b
  rw [runtime_observation_iff]
  change Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec
    (ScheduleDivergence.updatingDHost CallSchedule.emptyReply ScheduleDivergence.rightAtOne) (CallSchedule.entry CallSchedule.mixed) ↔ _
  rw [ScheduleDivergence.mixed_success_observations]
  cases b <;> simp [Behaviour.map]

theorem final_only_inhabited :
    History (runtimeHost emptyReply finalOnly) CallSchedule.mixed [] []
      (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store) ∧
    runtimeHost emptyReply finalOnly true
      (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store) [] .diverged :=
  ⟨runtime_history_include _ _ (NativeSchedule.count_history _), .inr ⟨rfl, rfl, rfl⟩⟩

theorem final_only_no_divergence : ¬ InstantiationDiverges (runtimeHost emptyReply finalOnly)
    CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] := by
  rw [runtime_divergence_iff]
  exact ScheduleDivergence.final_only_no_reached (coreReply emptyReply)

theorem final_only_observations :
    V1.Execution.behavioursOf (runtimeHost emptyReply finalOnly) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.returns []} := by
  ext b
  rw [runtime_observation_iff]
  change Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec
    (ScheduleDivergence.updatingDHost CallSchedule.emptyReply ScheduleDivergence.finalOnly) (CallSchedule.entry CallSchedule.mixed) ↔ _
  rw [ScheduleDivergence.final_only_observations]
  cases b <;> simp [Behaviour.map]

theorem mixed_trap_success (D : Bool → Nat → Prop) :
    Instantiation (runtimeHost rightTrapReply D) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
      (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) (CallSchedule.prepared CallSchedule.mixed).module .trap := by
  have hp : History (runtimeHost rightTrapReply D) CallSchedule.mixed [true, false] [.int .i32 7]
      (bump false (CallSchedule.prepared CallSchedule.mixed).store) := .values .initial (.inl ⟨rfl, rfl⟩)
  exact instantiate_of_outcome (runtime_lookup _ _ _) (.trap hp (.inl ⟨rfl, rfl⟩)) trivial

theorem post_trap_enabled : runtimeHost rightTrapReply postTrapOnly false
    (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) [] .diverged := .inr ⟨rfl, rfl, rfl⟩

theorem post_trap_no_divergence : ¬ InstantiationDiverges (runtimeHost rightTrapReply postTrapOnly)
    CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] := by
  rw [runtime_divergence_iff]
  exact ScheduleDivergence.post_trap_no_reached

theorem post_trap_observations :
    V1.Execution.behavioursOf (runtimeHost rightTrapReply postTrapOnly) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.traps} := by
  ext b
  rw [runtime_observation_iff]
  change Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec
    (ScheduleDivergence.updatingDHost CallSchedule.rightTrapReply ScheduleDivergence.postTrapOnly) (CallSchedule.entry CallSchedule.mixed) ↔ _
  rw [ScheduleDivergence.post_trap_observations]
  cases b <;> simp [Behaviour.map]

theorem zero_no_divergence (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) :
    ¬ InstantiationDiverges (runtimeHost reply D) CallSchedule.input (CallSchedule.sourceModule []) [.func ⟨0⟩, .func ⟨1⟩] := by
  rw [runtime_divergence_iff]
  exact ScheduleDivergence.zero_no_reached _ _
end Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Proofs
