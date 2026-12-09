module
public import Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergence
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergenceObservations
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergenceInstances
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergenceWitness
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergenceControls
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence
open NativeSchedule Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.Lime1.Execution.ToCore
variable {src : NativeHost} {R : CallSchedule.Replies} {schedule : List Bool}
variable {D : Bool → Silmaril.Wasm.Execution.Core.Store Bool → Prop}
variable {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool} {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
variable (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
variable (hD : ScheduleDivergence.DivergenceAdequate host R D schedule)
variable (hs : ReplyLift src R schedule) (hd : DLift src R D schedule) (hln : Lookup src schedule)
variable (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)

theorem pending_prefix (hl : Lookup src schedule) {b : Bool} {remaining : List Bool} {p : Values} {s : NativeStore}
    (hp : History src schedule (b :: remaining) p s) :
    Steps src (NoStart.initial (CallSchedule.prepared schedule)) (parked b remaining p s) :=
  Proofs.pending_prefix hl hp

theorem host_divergence_step (b : Bool) (s : NativeStore) (p : Values) (tail : List Admin)
    (hf : s.funcs[(address b).value]? = some (.host ⟨[], []⟩ b)) (hd : src b s [] .diverged) :
    Step src (wrap s (values p ++ .invoke (address b) :: tail)) (wrap s (values p ++ .invoke (address b) :: tail)) :=
  Proofs.host_divergence_step b s p tail hf hd

theorem site_divergence (hl : Lookup src schedule) {b : Bool} {remaining : List Bool} {p : Values} {s : NativeStore}
    (hp : History src schedule (b :: remaining) p s) (hd : src b s [] .diverged) :
    Diverges src (parked b remaining p s) :=
  Proofs.site_divergence hl hp hd

theorem initial_divergence_of_reached (hl : Lookup src schedule) (hr : ReachedNativeD src schedule) :
    Diverges src (NoStart.initial (CallSchedule.prepared schedule)) :=
  Proofs.initial_divergence_of_reached hl hr

theorem instantiation_divergence_iff_initial :
    InstantiationDiverges src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] ↔
      Diverges src (NoStart.initial (CallSchedule.prepared schedule)) :=
  Proofs.instantiation_divergence_iff_initial

theorem native_of_reached (hl : Lookup src schedule) (hr : ReachedNativeD src schedule) :
    InstantiationDiverges src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] :=
  Proofs.native_of_reached hl hr

theorem reached_lift (hs : ReplyLift src R schedule) (hd : DLift src R D schedule)
    (hr : ScheduleDivergence.ReachedD R D schedule) : ReachedNativeD src schedule :=
  Proofs.reached_lift hs hd hr

theorem transported_divergence {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hn : InstantiationDiverges src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]) :
    Silmaril.Wasm.Execution.Core.Diverges .spec host (CallSchedule.entry schedule) :=
  Proofs.transported_divergence hl hc hn

theorem divergence_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
    (hD : ScheduleDivergence.DivergenceAdequate host R D schedule)
    (hs : ReplyLift src R schedule) (hd : DLift src R D schedule) (hln : Lookup src schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] ↔
      ScheduleDivergence.ReachedD R D schedule :=
  Proofs.divergence_iff ha hlc hD hs hd hln hl hc

theorem native_reached_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
    (hD : ScheduleDivergence.DivergenceAdequate host R D schedule)
    (hs : ReplyLift src R schedule) (hd : DLift src R D schedule) (hln : Lookup src schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] ↔ ReachedNativeD src schedule :=
  Proofs.native_reached_iff ha hlc hD hs hd hln hl hc

theorem finite_run_iff (r : NativeResult) :
    (∃ d, Steps src (NoStart.initial (CallSchedule.prepared schedule)) d ∧ d.code = result r) ↔
    ∃ nt, Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r :=
  Proofs.finite_run_iff r

theorem native_behaviour_cases (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule) (hD : ScheduleDivergence.DivergenceAdequate host R D schedule) (hs : ReplyLift src R schedule) (hd : DLift src R D schedule) (hln : Lookup src schedule) (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf src (NoStart.initial (CallSchedule.prepared schedule)) ↔
      ((∃ t, CallSchedule.Outcome R schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, CallSchedule.Outcome R schedule t (.values [])) ∧ b = .returns []) ∨
      (ScheduleDivergence.ReachedD R D schedule ∧ b = .diverges) :=
  Proofs.native_behaviour_cases ha hlc hD hs hd hln hl hc b

theorem observation_iff (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule) (hD : ScheduleDivergence.DivergenceAdequate host R D schedule) (hs : ReplyLift src R schedule) (hd : DLift src R D schedule) (hln : Lookup src schedule) (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf src (NoStart.initial (CallSchedule.prepared schedule)) ↔
      Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec host (CallSchedule.entry schedule) :=
  Proofs.observation_iff ha hlc hD hs hd hln hl hc b

theorem observations (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule) (hD : ScheduleDivergence.DivergenceAdequate host R D schedule) (hs : ReplyLift src R schedule) (hd : DLift src R D schedule) (hln : Lookup src schedule) (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf src (NoStart.initial (CallSchedule.prepared schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec host (CallSchedule.entry schedule) :=
  Proofs.observations ha hlc hD hs hd hln hl hc

theorem instantiated_observations (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule) (hD : ScheduleDivergence.DivergenceAdequate host R D schedule) (hs : ReplyLift src R schedule) (hd : DLift src R D schedule) (hln : Lookup src schedule) (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) {c : Silmaril.Wasm.Execution.Core.Config Bool}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source schedule) [.func 0, .func 1] c) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf src (NoStart.initial (CallSchedule.prepared schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec host c :=
  Proofs.instantiated_observations ha hlc hD hs hd hln hl hc hi

theorem runtime_history_erase (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop)
    {schedule remaining : List Bool} {p : Values} {s : NativeStore}
    (hp : History (runtimeHost reply D) schedule remaining p s) : History (NativeSchedule.runtimeHost reply) schedule remaining p s :=
  Proofs.runtime_history_erase reply D hp

theorem runtime_history_include (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop)
    {schedule remaining : List Bool} {p : Values} {s : NativeStore}
    (hp : History (NativeSchedule.runtimeHost reply) schedule remaining p s) : History (runtimeHost reply D) schedule remaining p s :=
  Proofs.runtime_history_include reply D hp

theorem runtime_lookup (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) :
    Lookup (runtimeHost reply D) schedule :=
  Proofs.runtime_lookup reply D schedule

theorem runtime_reply_lift (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) :
    ReplyLift (runtimeHost reply D) (coreReplies reply) schedule :=
  Proofs.runtime_reply_lift reply D schedule

theorem runtime_D_lift (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) :
    DLift (runtimeHost reply D) (coreReplies reply) (fun b s => D b s.globals.length) schedule :=
  Proofs.runtime_D_lift reply D schedule

theorem runtime_compatible (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply D) (runtimeHost reply D) :=
  Proofs.runtime_compatible reply D

theorem core_compatible (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply D) (coreHost reply D) :=
  Proofs.core_compatible reply D

theorem finite_core_compatible (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (NativeSchedule.runtimeHost reply) (coreHost reply D) :=
  Proofs.finite_core_compatible reply D

theorem runtime_divergence_iff (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) :
    InstantiationDiverges (runtimeHost reply D) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] ↔
    ScheduleDivergence.ReachedD (coreReplies reply) (fun b s => D b s.globals.length) schedule :=
  Proofs.runtime_divergence_iff reply D schedule

theorem runtime_observations (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSchedule.prepared schedule))) =
    Silmaril.Wasm.Execution.Core.behavioursOf .spec (coreHost reply D) (CallSchedule.entry schedule) :=
  Proofs.runtime_observations reply D schedule

theorem runtime_observation_iff (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSchedule.prepared schedule)) ↔
    Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec (coreHost reply D) (CallSchedule.entry schedule) :=
  Proofs.runtime_observation_iff reply D schedule b

theorem count_success (D : Bool → Nat → Prop) (schedule : List Bool) :
    Instantiation (runtimeHost emptyReply D) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      (schedule.foldl (fun s b => bump b s) (CallSchedule.prepared schedule).store) (CallSchedule.prepared schedule).module (.values []) :=
  Proofs.count_success D schedule

theorem mixed_word_history (D : Bool → Nat → Prop) :
    History (runtimeHost wordReply D) CallSchedule.mixed [true, false] [.int .i32 7]
      (bump false (CallSchedule.prepared CallSchedule.mixed).store) :=
  Proofs.mixed_word_history D

theorem mixed_word_pending (D : Bool → Nat → Prop) :
    Steps (runtimeHost wordReply D) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed))
      (parked true [false] [.int .i32 7] (bump false (CallSchedule.prepared CallSchedule.mixed).store)) :=
  Proofs.mixed_word_pending D

theorem mixed_word_divergence : InstantiationDiverges (runtimeHost wordReply rightAtOne)
    CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] :=
  Proofs.mixed_word_divergence

theorem mixed_word_observations :
    V1.Execution.behavioursOf (runtimeHost wordReply rightAtOne) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.diverges} :=
  Proofs.mixed_word_observations

theorem wrong_token_enabled :
    runtimeHost wordReply leftAtOne false (bump false (CallSchedule.prepared CallSchedule.mixed).store) [] .diverged ∧
    ¬ runtimeHost wordReply leftAtOne true (bump false (CallSchedule.prepared CallSchedule.mixed).store) [] .diverged :=
  Proofs.wrong_token_enabled

theorem wrong_token_self_step :
    Step (runtimeHost wordReply leftAtOne)
      (parked false [false] [.int .i32 7] (bump false (CallSchedule.prepared CallSchedule.mixed).store))
      (parked false [false] [.int .i32 7] (bump false (CallSchedule.prepared CallSchedule.mixed).store)) :=
  Proofs.wrong_token_self_step

theorem wrong_token_no_divergence : ¬ InstantiationDiverges (runtimeHost wordReply leftAtOne)
    CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] :=
  Proofs.wrong_token_no_divergence

theorem wrong_token_observations :
    V1.Execution.behavioursOf (runtimeHost wordReply leftAtOne) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = ∅ :=
  Proofs.wrong_token_observations

theorem mixed_success_and_divergence :
    Instantiation (runtimeHost emptyReply rightAtOne) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
      (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store) (CallSchedule.prepared CallSchedule.mixed).module (.values []) ∧
    InstantiationDiverges (runtimeHost emptyReply rightAtOne) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] :=
  Proofs.mixed_success_and_divergence

theorem mixed_success_observations :
    V1.Execution.behavioursOf (runtimeHost emptyReply rightAtOne) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.returns [], .diverges} :=
  Proofs.mixed_success_observations

theorem final_only_inhabited :
    History (runtimeHost emptyReply finalOnly) CallSchedule.mixed [] []
      (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store) ∧
    runtimeHost emptyReply finalOnly true
      (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store) [] .diverged :=
  Proofs.final_only_inhabited

theorem final_only_no_divergence : ¬ InstantiationDiverges (runtimeHost emptyReply finalOnly)
    CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] :=
  Proofs.final_only_no_divergence

theorem final_only_observations :
    V1.Execution.behavioursOf (runtimeHost emptyReply finalOnly) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.returns []} :=
  Proofs.final_only_observations

theorem mixed_trap_success (D : Bool → Nat → Prop) :
    Instantiation (runtimeHost rightTrapReply D) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
      (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) (CallSchedule.prepared CallSchedule.mixed).module .trap :=
  Proofs.mixed_trap_success D

theorem post_trap_enabled : runtimeHost rightTrapReply postTrapOnly false
    (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) [] .diverged :=
  Proofs.post_trap_enabled

theorem post_trap_no_divergence : ¬ InstantiationDiverges (runtimeHost rightTrapReply postTrapOnly)
    CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] :=
  Proofs.post_trap_no_divergence

theorem post_trap_observations :
    V1.Execution.behavioursOf (runtimeHost rightTrapReply postTrapOnly) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed)) = {.traps} :=
  Proofs.post_trap_observations

theorem zero_no_divergence (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) :
    ¬ InstantiationDiverges (runtimeHost reply D) CallSchedule.input (CallSchedule.sourceModule []) [.func ⟨0⟩, .func ⟨1⟩] :=
  Proofs.zero_no_divergence reply D

theorem singleton_right_divergence : InstantiationDiverges (runtimeHost emptyReply (fun b k => b = true ∧ k = 0))
    CallSchedule.input (CallSchedule.sourceModule [true]) [.func ⟨0⟩, .func ⟨1⟩] :=
  Proofs.singleton_right_divergence

theorem two_import_divergence : InstantiationDiverges (runtimeHost wordReply rightAtOne)
    CallSchedule.input (CallSchedule.sourceModule [false, true]) [.func ⟨0⟩, .func ⟨1⟩] :=
  Proofs.two_import_divergence

theorem zero_observations (D : Bool → Nat → Prop) :
    V1.Execution.behavioursOf (runtimeHost emptyReply D) (NoStart.initial (CallSchedule.prepared [])) = {.returns []} :=
  Proofs.zero_observations D

theorem chosen_reply_then_D (ns : NativeStore)
    (hn : History (runtimeHost wordReply (fun b k => b = false ∧ k = 2)) CallSchedule.mixed [true, false] [.int .i32 7] ns)
    (hrel : StoreRel ns (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) :
    ∃ nt, runtimeHost wordReply (fun b k => b = false ∧ k = 2) true ns [] (.returned nt (.values [.int .i32 101])) ∧
      History (runtimeHost wordReply (fun b k => b = false ∧ k = 2)) CallSchedule.mixed [false] [.int .i32 7, .int .i32 101] nt ∧
      StoreRel nt (CallSchedule.bump true (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) ∧
      runtimeHost wordReply (fun b k => b = false ∧ k = 2) false nt [] .diverged :=
  Proofs.chosen_reply_then_D ns hn hrel

theorem forward_reply_not_D_lift :
    HostSemantics.Compatible V1.Func.toLime (NativeSchedule.runtimeHost wordReply) (NativeSchedule.runtimeHost wordReply) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (NativeSchedule.runtimeHost wordReply) (coreHost wordReply (fun _ _ => True)) ∧
    ReplyLift (NativeSchedule.runtimeHost wordReply) (coreReplies wordReply) CallSchedule.mixed ∧
    Lookup (NativeSchedule.runtimeHost wordReply) CallSchedule.mixed ∧
    ¬ DLift (NativeSchedule.runtimeHost wordReply) (coreReplies wordReply) (fun _ _ => True) CallSchedule.mixed :=
  Proofs.forward_reply_not_D_lift

theorem absent_observations :
    V1.Execution.behavioursOf (fun _ _ _ _ => False) (NoStart.initial (CallSchedule.prepared [true])) = ∅ :=
  Proofs.absent_observations

end Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence
