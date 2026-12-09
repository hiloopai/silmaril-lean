module
public import Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence
open NativeSchedule Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

-- Same actual preparation and distinct index/address/token0/1; defined start2.
example (schedule : List Bool) : prepare? CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] =
    some (CallSchedule.prepared schedule) := CallSchedule.prepare_exact schedule
example (D : Bool → Nat → Prop) : ¬ InstantiationDiverges (runtimeHost wordReply D) CallSchedule.input
    (CallSchedule.sourceModule []) [.func ⟨0⟩, .func ⟨1⟩] := zero_no_divergence wordReply D
example : InstantiationDiverges (runtimeHost emptyReply (fun b k => b = true ∧ k = 0)) CallSchedule.input
    (CallSchedule.sourceModule [true]) [.func ⟨0⟩, .func ⟨1⟩] := singleton_right_divergence
example : InstantiationDiverges (runtimeHost wordReply rightAtOne) CallSchedule.input
    (CallSchedule.sourceModule [false, true]) [.func ⟨0⟩, .func ⟨1⟩] := two_import_divergence

-- Real native pending-head prefix: host1/count1 sees added9, prefix7, tailcall0.
example (D : Bool → Nat → Prop) : Steps (runtimeHost wordReply D) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed))
    (parked true [false] [.int .i32 7] (bump false (CallSchedule.prepared CallSchedule.mixed).store)) := mixed_word_pending D
example : (bump false (CallSchedule.prepared CallSchedule.mixed).store).globals = [global false] ∧
    (bump false (CallSchedule.prepared CallSchedule.mixed).store).funcs[(address true).value]? = some (.host ⟨[], []⟩ true) := ⟨rfl, rfl⟩
example : Diverges (runtimeHost wordReply rightAtOne)
    (parked true [false] [.int .i32 7] (bump false (CallSchedule.prepared CallSchedule.mixed).store)) :=
  site_divergence (runtime_lookup _ _ _) (mixed_word_history _) (.inr ⟨rfl, rfl, rfl, rfl⟩)
example : InstantiationDiverges (runtimeHost wordReply rightAtOne) CallSchedule.input
    (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] := mixed_word_divergence
example : V1.Execution.behavioursOf (runtimeHost wordReply rightAtOne) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.diverges} :=
  mixed_word_observations

-- Same ACTUALLY reached native store: wrong tokenfalse D genuinely enabled,
-- correct pendingtrue D false. A local wrong-token self-step is real, but not this prefix's next step.
example : runtimeHost wordReply leftAtOne false (bump false (CallSchedule.prepared CallSchedule.mixed).store) [] .diverged ∧
    ¬ runtimeHost wordReply leftAtOne true (bump false (CallSchedule.prepared CallSchedule.mixed).store) [] .diverged := wrong_token_enabled
example : Step (runtimeHost wordReply leftAtOne)
    (parked false [false] [.int .i32 7] (bump false (CallSchedule.prepared CallSchedule.mixed).store))
    (parked false [false] [.int .i32 7] (bump false (CallSchedule.prepared CallSchedule.mixed).store)) := wrong_token_self_step
example : ¬ InstantiationDiverges (runtimeHost wordReply leftAtOne) CallSchedule.input
    (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] := wrong_token_no_divergence
example : V1.Execution.behavioursOf (runtimeHost wordReply leftAtOne) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = ∅ := wrong_token_observations
example : Steps (runtimeHost wordReply leftAtOne) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed))
    (resultFrame (bump false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)))
      (.values [.int .i32 7, .int .i32 101, .int .i32 9])) :=
  outcome_frame (runtime_lookup _ _ _) (.values (runtime_history_include _ _ NativeSchedule.mixed_word_history))

-- Both finite success and genuine native infinite execution, not success used as termination.
example : Instantiation (runtimeHost emptyReply rightAtOne) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
    (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store) (CallSchedule.prepared CallSchedule.mixed).module (.values []) ∧
    InstantiationDiverges (runtimeHost emptyReply rightAtOne) CallSchedule.input
      (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] := mixed_success_and_divergence
example : V1.Execution.behavioursOf (runtimeHost emptyReply rightAtOne) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.returns [], .diverges} := mixed_success_observations

-- Final-store D enabled with completed native history; no remaining call, no global divergence.
example : History (runtimeHost emptyReply finalOnly) CallSchedule.mixed [] []
    (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store) ∧
    runtimeHost emptyReply finalOnly true (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store) [] .diverged :=
  final_only_inhabited
example : Instantiation (runtimeHost emptyReply finalOnly) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
    (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store) (CallSchedule.prepared CallSchedule.mixed).module (.values []) :=
  count_success finalOnly CallSchedule.mixed
example : ¬ InstantiationDiverges (runtimeHost emptyReply finalOnly) CallSchedule.input
    (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] := final_only_no_divergence
example : V1.Execution.behavioursOf (runtimeHost emptyReply finalOnly) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.returns []} := final_only_observations

-- Second-host trap actually skips final0 and clears7; D enabled in that actual post-store is ineligible.
example : Instantiation (runtimeHost rightTrapReply postTrapOnly) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
    (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) (CallSchedule.prepared CallSchedule.mixed).module .trap := mixed_trap_success postTrapOnly
example : runtimeHost rightTrapReply postTrapOnly false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) [] .diverged := post_trap_enabled
example : (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)).globals = [global false, global true] ∧
    (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)).funcs[(address false).value]? = some (.host ⟨[], []⟩ false) := ⟨rfl, rfl⟩
example : ¬ InstantiationDiverges (runtimeHost rightTrapReply postTrapOnly) CallSchedule.input
    (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] := post_trap_no_divergence
example : V1.Execution.behavioursOf (runtimeHost rightTrapReply postTrapOnly) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.traps} := post_trap_observations

-- Inhabited no-response/preparation-success is neither a result nor a divergence.
example : V1.Execution.behavioursOf (fun _ _ _ _ => False) (NoStart.initial (CallSchedule.prepared [true])) = ∅ := absent_observations

-- BOTH unilateral contracts plus finite ReplyLift still do not imply DLift.
example : HostSemantics.Compatible V1.Func.toLime (NativeSchedule.runtimeHost wordReply) (NativeSchedule.runtimeHost wordReply) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (NativeSchedule.runtimeHost wordReply) (coreHost wordReply (fun _ _ => True)) ∧
    ReplyLift (NativeSchedule.runtimeHost wordReply) (coreReplies wordReply) CallSchedule.mixed ∧
    Lookup (NativeSchedule.runtimeHost wordReply) CallSchedule.mixed ∧
    ¬ DLift (NativeSchedule.runtimeHost wordReply) (coreReplies wordReply) (fun _ _ => True) CallSchedule.mixed := forward_reply_not_D_lift

-- Universally arbitrary chosen endpoint -> second returned lift -> third D at THAT produced nt.
example (ns : NativeStore)
    (hn : History (runtimeHost wordReply (fun b k => b = false ∧ k = 2)) CallSchedule.mixed [true, false] [.int .i32 7] ns)
    (hr : StoreRel ns (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) :
    ∃ nt, runtimeHost wordReply (fun b k => b = false ∧ k = 2) true ns [] (.returned nt (.values [.int .i32 101])) ∧
      History (runtimeHost wordReply (fun b k => b = false ∧ k = 2)) CallSchedule.mixed [false] [.int .i32 7, .int .i32 101] nt ∧
      StoreRel nt (CallSchedule.bump true (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) ∧
      runtimeHost wordReply (fun b k => b = false ∧ k = 2) false nt [] .diverged := chosen_reply_then_D ns hn hr
example : History (runtimeHost wordReply (fun b k => b = false ∧ k = 2)) CallSchedule.mixed [true, false] [.int .i32 7]
    (bump false (CallSchedule.prepared CallSchedule.mixed).store) := mixed_word_history _

-- Every actual Core admitted entry, existing public observers, concrete contracts for all schedules/replies/D.
example (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool)
    {c : Silmaril.Wasm.Execution.Core.Config Bool}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec (coreHost reply D) (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source schedule) [.func 0, .func 1] c) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSchedule.prepared schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec (coreHost reply D) c :=
  instantiated_observations (ScheduleDivergence.updating_returned (coreReply reply) _ schedule)
    (CallSchedule.updating_lookup (coreReply reply) schedule) (ScheduleDivergence.updating_divergence (coreReply reply) _ schedule)
    (runtime_reply_lift reply D schedule) (runtime_D_lift reply D schedule) (runtime_lookup reply D schedule)
    (runtime_compatible reply D) (core_compatible reply D) hi
end Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence

#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.pending_prefix
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.host_divergence_step
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.site_divergence
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.initial_divergence_of_reached
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.instantiation_divergence_iff_initial
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.native_of_reached
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.reached_lift
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.transported_divergence
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.divergence_iff
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.native_reached_iff
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.finite_run_iff
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.native_behaviour_cases
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.observation_iff
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.observations
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.instantiated_observations
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.runtime_history_erase
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.runtime_history_include
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.runtime_lookup
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.runtime_reply_lift
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.runtime_D_lift
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.runtime_compatible
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.core_compatible
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.finite_core_compatible
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.runtime_divergence_iff
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.runtime_observations
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.runtime_observation_iff
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.count_success
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.mixed_word_history
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.mixed_word_pending
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.mixed_word_divergence
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.mixed_word_observations
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.wrong_token_enabled
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.wrong_token_self_step
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.wrong_token_no_divergence
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.wrong_token_observations
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.mixed_success_and_divergence
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.mixed_success_observations
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.final_only_inhabited
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.final_only_no_divergence
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.final_only_observations
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.mixed_trap_success
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.post_trap_enabled
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.post_trap_no_divergence
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.post_trap_observations
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.zero_no_divergence
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.singleton_right_divergence
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.two_import_divergence
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.zero_observations
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.chosen_reply_then_D
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.forward_reply_not_D_lift
#print axioms Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.absent_observations
