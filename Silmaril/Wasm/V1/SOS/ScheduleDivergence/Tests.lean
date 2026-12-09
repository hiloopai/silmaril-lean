module
public import Silmaril.Wasm.V1.SOS.ScheduleDivergence.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleDivergence
open Silmaril.Wasm.Execution.Core CallSchedule

-- Genuine admission remains the two-import/start2/Bool program, not invoke-only fiction.
example (host : HostSemantics Bool) : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore
    (source mixed) [.func 0, .func 1] (entry mixed) := exists_entry mixed host
example {host : HostSemantics Bool} {R : Replies} {D : Bool → Store Bool → Prop} {schedule : List Bool}
    (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {c : Config Bool} (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c) :
    Diverges .spec host c ↔ ReachedD R D schedule := instantiated_divergence_iff ha hl hd hc

-- Returned and D adequacy are independent and indexed by actual token/store.
example (reply : Bool → Store Bool → NativeResult) (D E : Bool → Store Bool → Prop) (schedule : List Bool) :
    Adequate (updatingDHost reply D) (updatingReplies reply) schedule ∧
    DivergenceAdequate (updatingDHost reply E) (updatingReplies reply) E schedule :=
  ⟨updating_returned reply D schedule, updating_divergence reply E schedule⟩
example : behavioursOf .spec (updatingDHost emptyReply (fun _ _ => True)) (entry []) = {.returns []} := zero_observations _
example : ¬ Diverges .spec (updatingDHost emptyReply (fun _ _ => True)) (entry []) :=
  fun h => zero_no_reached _ _ ((updating_divergence_iff _ _ []).mp h)

-- Actual second host, actual changed store, retained raw prefix and genuine infinite trace.
example : Steps .spec (updatingDHost wordReply rightAtOne) (entry mixed)
    (parked true [false] [.int .i32 7] (bump false (store mixed))) := mixed_word_pending
example : (bump false (store mixed)).globals = [global false] := rfl
example : Diverges .spec (updatingDHost wordReply rightAtOne) (entry mixed) := mixed_word_divergence
example : behavioursOf .spec (updatingDHost wordReply rightAtOne) (entry mixed) = {.diverges} := mixed_word_observations

-- Same reached count1 store really enables D for host0, but pending host is1.
example : Steps .spec (updatingDHost wordReply leftAtOne) (entry mixed)
    (parked true [false] [.int .i32 7] (bump false (store mixed))) := by
  apply reached_site (updating_returned wordReply leftAtOne mixed) (updating_lookup wordReply mixed)
  exact .values .initial ⟨rfl, rfl⟩
example : updatingDHost wordReply leftAtOne false (bump false (store mixed)) [] .diverged ∧
    ¬ updatingDHost wordReply leftAtOne true (bump false (store mixed)) [] .diverged := wrong_token_enabled
example : ¬ Diverges .spec (updatingDHost wordReply leftAtOne) (entry mixed) := wrong_token_no_divergence
example : behavioursOf .spec (updatingDHost wordReply leftAtOne) (entry mixed) = ∅ := wrong_token_observations

-- May-return and may-diverge genuinely coexist; no determinism/termination postulate.
example : Entry.Finishes .spec (updatingDHost emptyReply rightAtOne) (entry mixed)
    (done (mixed.foldl (fun s b => bump b s) (store mixed)) (.values [])) (.values []) ∧
    Diverges .spec (updatingDHost emptyReply rightAtOne) (entry mixed) := mixed_success_and_divergence
example : behavioursOf .spec (updatingDHost emptyReply rightAtOne) (entry mixed) = {.returns [], .diverges} := mixed_success_observations

-- Completed history is inhabited and its exact final store really offers D; no call pending.
example : History (updatingReplies emptyReply) mixed [] [] (mixed.foldl (fun s b => bump b s) (store mixed)) ∧
    updatingDHost emptyReply finalOnly true (mixed.foldl (fun s b => bump b s) (store mixed)) [] .diverged := final_only_inhabited
example : Entry.Finishes .spec (updatingDHost emptyReply finalOnly) (entry mixed)
    (done (mixed.foldl (fun s b => bump b s) (store mixed)) (.values [])) (.values []) := empty_finish _ _
example : ¬ Diverges .spec (updatingDHost emptyReply finalOnly) (entry mixed) := final_only_no_divergence
example : behavioursOf .spec (updatingDHost emptyReply finalOnly) (entry mixed) = {.returns []} := final_only_observations

-- Second-host trap skips the eligible-looking third0, clears7, returns at globals[9,17].
example : Entry.Finishes .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed)
    (done (bump true (bump false (store mixed))) .trap) .trap := post_trap_finish
example : updatingDHost rightTrapReply postTrapOnly false (bump true (bump false (store mixed))) [] .diverged := post_trap_enabled
example : ¬ Diverges .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed) := post_trap_no_divergence
example : behavioursOf .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed) = {.traps} := post_trap_observations

-- The actual reached trap residual has BOTH a prefix and pending tail. Either may be partially erased.
example : Steps .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed)
    (trapped (coreValues [.int .i32 7]) (calls [false]) (bump true (bump false (store mixed)))) := mixed_trap_residual_reached
example (host : HostSemantics Bool) (s : Store Bool) :
    Step .spec host (trapped (coreValues [.int .i32 7]) (calls [false]) s) (trapped [] (calls [false]) s) := partial_prefix_step host s
example (host : HostSemantics Bool) (s : Store Bool) :
    Step .spec host (trapped (coreValues [.int .i32 7]) (calls [false]) s) (trapped (coreValues [.int .i32 7]) [] s) := partial_tail_step host s
example (s : Store Bool) :
    stage (.trapped [] (calls [false]) s) = stage (.trapped (coreValues [.int .i32 7]) (calls [false]) s) ∧
    residue (.trapped [] (calls [false]) s) < residue (.trapped (coreValues [.int .i32 7]) (calls [false]) s) := by
  change 2 = 2 ∧ 2 < 3
  decide
example (s : Store Bool) :
    stage (.trapped (coreValues [.int .i32 7]) [] s) = stage (.trapped (coreValues [.int .i32 7]) (calls [false]) s) ∧
    residue (.trapped (coreValues [.int .i32 7]) [] s) < residue (.trapped (coreValues [.int .i32 7]) (calls [false]) s) := by
  change 2 = 2 ∧ 2 < 3
  decide
#print axioms descent
#print axioms no_divergence
#print axioms reached_site
#print axioms site_divergence
#print axioms entry_body_divergence_iff
#print axioms divergence_iff
#print axioms instantiated_divergence_iff
#print axioms behaviour_iff
#print axioms behaviour_cases
#print axioms instantiated_behaviours
#print axioms observations
#print axioms instantiated_observations
#print axioms updating_returned
#print axioms updating_divergence
#print axioms updating_divergence_iff
#print axioms updating_observations
#print axioms updating_history_length
#print axioms mixed_head_count
#print axioms word_no_finite
#print axioms word_observations
#print axioms empty_history_values
#print axioms empty_outcome_result
#print axioms empty_finish
#print axioms empty_observations
#print axioms mixed_right_reached
#print axioms mixed_word_pending
#print axioms mixed_word_divergence
#print axioms mixed_word_observations
#print axioms wrong_token_no_reached
#print axioms wrong_token_enabled
#print axioms wrong_token_no_divergence
#print axioms wrong_token_observations
#print axioms mixed_success_and_divergence
#print axioms mixed_success_observations
#print axioms final_only_no_reached
#print axioms final_only_no_divergence
#print axioms final_only_inhabited
#print axioms final_only_observations
#print axioms right_trap_history_bound
#print axioms post_trap_no_reached
#print axioms right_trap_no_values
#print axioms post_trap_finish
#print axioms mixed_trap_residual_reached
#print axioms partial_prefix_step
#print axioms partial_tail_step
#print axioms post_trap_enabled
#print axioms post_trap_no_divergence
#print axioms post_trap_observations
#print axioms zero_no_reached
#print axioms zero_observations
end Silmaril.Wasm.V1.SOS.ScheduleDivergence
