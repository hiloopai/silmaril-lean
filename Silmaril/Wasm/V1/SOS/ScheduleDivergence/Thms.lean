module
public import Silmaril.Wasm.V1.SOS.ScheduleDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleDivergenceRank
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleDivergence
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleDivergenceInstances
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleDivergenceWitness
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleDivergence
open Silmaril.Wasm.Execution.Core CallSchedule
variable {host : HostSemantics Bool} {R : Replies} {D : Bool → Store Bool → Prop} {schedule : List Bool}

theorem descent (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {a : Control} {d : Config Bool} (hp : Admitted R schedule a) (hs : Step .spec host (config a) d) :
    ∃ b, d = config b ∧ Admitted R schedule b ∧
      ((stage b < stage a ∨ (stage b = stage a ∧ residue b < residue a)) ∨ ReachedD R D schedule) :=
  Proofs.descent ha hl hd hp hs

theorem no_divergence (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    (hn : ¬ ReachedD R D schedule) {a : Control} (hp : Admitted R schedule a) : ¬ Diverges .spec host (config a) :=
  Proofs.no_divergence ha hl hd hn hp

theorem reached_site (ha : Adequate host R schedule) (hl : Lookup R schedule)
    {b : Bool} {remaining : List Bool} {p : Values} {s : Store Bool}
    (hp : History R schedule (b :: remaining) p s) : Steps .spec host (entry schedule) (parked b remaining p s) :=
  Proofs.reached_site ha hl hp

theorem site_divergence (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {b : Bool} {remaining : List Bool} {p : Values} {s : Store Bool}
    (hp : History R schedule (b :: remaining) p s) (hD : D b s) :
    Diverges .spec host (parked b remaining p s) :=
  Proofs.site_divergence hl hd hp hD

theorem entry_body_divergence_iff : Diverges .spec host (entry schedule) ↔ Diverges .spec host (body schedule [] (store schedule)) :=
  Proofs.entry_body_divergence_iff

theorem divergence_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule) :
    Diverges .spec host (entry schedule) ↔ ReachedD R D schedule :=
  Proofs.divergence_iff ha hl hd

theorem instantiated_divergence_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {c : Config Bool} (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c) :
    Diverges .spec host c ↔ ReachedD R D schedule :=
  Proofs.instantiated_divergence_iff ha hl hd hc

theorem behaviour_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (entry schedule) ↔
      (∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ ReachedD R D schedule) :=
  Proofs.behaviour_iff ha hl hd b

theorem behaviour_cases (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (entry schedule) ↔
      ((∃ t, Outcome R schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D schedule ∧ b = .diverges) :=
  Proofs.behaviour_cases ha hl hd b

theorem instantiated_behaviours (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {c : Config Bool} (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c)
    (b : Behaviour Val) :
    b ∈ behavioursOf .spec host c ↔
      ((∃ t, Outcome R schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D schedule ∧ b = .diverges) :=
  Proofs.instantiated_behaviours ha hl hd hc b

theorem observations (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule) :
    behavioursOf .spec host (entry schedule) = {b |
      ((∃ t, Outcome R schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D schedule ∧ b = .diverges)} :=
  Proofs.observations ha hl hd

theorem instantiated_observations (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {c : Config Bool} (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c) :
    behavioursOf .spec host c = {b |
      ((∃ t, Outcome R schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D schedule ∧ b = .diverges)} :=
  Proofs.instantiated_observations ha hl hd hc

theorem updating_returned (reply : Bool → Store Bool → NativeResult) (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    Adequate (updatingDHost reply D) (updatingReplies reply) schedule :=
  Proofs.updating_returned reply D schedule

theorem updating_divergence (reply : Bool → Store Bool → NativeResult) (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    DivergenceAdequate (updatingDHost reply D) (updatingReplies reply) D schedule :=
  Proofs.updating_divergence reply D schedule

theorem updating_divergence_iff (reply : Bool → Store Bool → NativeResult) (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    Diverges .spec (updatingDHost reply D) (entry schedule) ↔ ReachedD (updatingReplies reply) D schedule :=
  Proofs.updating_divergence_iff reply D schedule

theorem updating_observations (reply : Bool → Store Bool → NativeResult) (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    behavioursOf .spec (updatingDHost reply D) (entry schedule) = {b |
      ((∃ t, Outcome (updatingReplies reply) schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome (updatingReplies reply) schedule t (.values [])) ∧ b = .returns []) ∨
      (ReachedD (updatingReplies reply) D schedule ∧ b = .diverges)} :=
  Proofs.updating_observations reply D schedule

theorem updating_history_length (reply : Bool → Store Bool → NativeResult)
    {schedule remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies reply) schedule remaining p s) : s.globals.length + remaining.length = schedule.length :=
  Proofs.updating_history_length reply h

theorem mixed_head_count (reply : Bool → Store Bool → NativeResult) {b : Bool} {remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies reply) mixed (b :: remaining) p s) :
    (b = false ∧ s.globals.length = 0) ∨ (b = true ∧ s.globals.length = 1) ∨ (b = false ∧ s.globals.length = 2) :=
  Proofs.mixed_head_count reply h

theorem word_no_finite (D : Bool → Store Bool → Prop) (schedule : List Bool) (hne : schedule ≠ []) (d : Config Bool) (r : Result) :
    ¬ Entry.Finishes .spec (updatingDHost wordReply D) (entry schedule) d r :=
  Proofs.word_no_finite D schedule hne d r

theorem word_observations (D : Bool → Store Bool → Prop) (schedule : List Bool) (hne : schedule ≠ []) :
    behavioursOf .spec (updatingDHost wordReply D) (entry schedule) =
      {b | b = .diverges ∧ ReachedD (updatingReplies wordReply) D schedule} :=
  Proofs.word_observations D schedule hne

theorem empty_history_values {schedule remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies emptyReply) schedule remaining p s) : p = [] :=
  Proofs.empty_history_values h

theorem empty_outcome_result {schedule : List Bool} {s : Store Bool} {r : NativeResult}
    (h : Outcome (updatingReplies emptyReply) schedule s r) : r = .values [] :=
  Proofs.empty_outcome_result h

theorem empty_finish (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    Entry.Finishes .spec (updatingDHost emptyReply D) (entry schedule)
      (done (schedule.foldl (fun s b => bump b s) (store schedule)) (.values [])) (.values []) :=
  Proofs.empty_finish D schedule

theorem empty_observations (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    behavioursOf .spec (updatingDHost emptyReply D) (entry schedule) =
      {b | b = .returns [] ∨ (b = .diverges ∧ ReachedD (updatingReplies emptyReply) D schedule)} :=
  Proofs.empty_observations D schedule

theorem mixed_right_reached (reply : Bool → Store Bool → NativeResult) (q : Values)
    (he : reply false (store mixed) = .values q) : ReachedD (updatingReplies reply) rightAtOne mixed :=
  Proofs.mixed_right_reached reply q he

theorem mixed_word_pending : Steps .spec (updatingDHost wordReply rightAtOne) (entry mixed)
    (parked true [false] [.int .i32 7] (bump false (store mixed))) :=
  Proofs.mixed_word_pending

theorem mixed_word_divergence : Diverges .spec (updatingDHost wordReply rightAtOne) (entry mixed) :=
  Proofs.mixed_word_divergence

theorem mixed_word_observations : behavioursOf .spec (updatingDHost wordReply rightAtOne) (entry mixed) = {.diverges} :=
  Proofs.mixed_word_observations

theorem wrong_token_no_reached (reply : Bool → Store Bool → NativeResult) : ¬ ReachedD (updatingReplies reply) leftAtOne mixed :=
  Proofs.wrong_token_no_reached reply

theorem wrong_token_enabled :
    updatingDHost wordReply leftAtOne false (bump false (store mixed)) [] .diverged ∧
    ¬ updatingDHost wordReply leftAtOne true (bump false (store mixed)) [] .diverged :=
  Proofs.wrong_token_enabled

theorem wrong_token_no_divergence : ¬ Diverges .spec (updatingDHost wordReply leftAtOne) (entry mixed) :=
  Proofs.wrong_token_no_divergence

theorem wrong_token_observations : behavioursOf .spec (updatingDHost wordReply leftAtOne) (entry mixed) = ∅ :=
  Proofs.wrong_token_observations

theorem mixed_success_and_divergence :
    Entry.Finishes .spec (updatingDHost emptyReply rightAtOne) (entry mixed)
      (done (mixed.foldl (fun s b => bump b s) (store mixed)) (.values [])) (.values []) ∧
    Diverges .spec (updatingDHost emptyReply rightAtOne) (entry mixed) :=
  Proofs.mixed_success_and_divergence

theorem mixed_success_observations : behavioursOf .spec (updatingDHost emptyReply rightAtOne) (entry mixed) = {.returns [], .diverges} :=
  Proofs.mixed_success_observations

theorem final_only_no_reached (reply : Bool → Store Bool → NativeResult) : ¬ ReachedD (updatingReplies reply) finalOnly mixed :=
  Proofs.final_only_no_reached reply

theorem final_only_no_divergence : ¬ Diverges .spec (updatingDHost emptyReply finalOnly) (entry mixed) :=
  Proofs.final_only_no_divergence

theorem final_only_inhabited :
    History (updatingReplies emptyReply) mixed [] [] (mixed.foldl (fun s b => bump b s) (store mixed)) ∧
    updatingDHost emptyReply finalOnly true (mixed.foldl (fun s b => bump b s) (store mixed)) [] .diverged :=
  Proofs.final_only_inhabited

theorem final_only_observations : behavioursOf .spec (updatingDHost emptyReply finalOnly) (entry mixed) = {.returns []} :=
  Proofs.final_only_observations

theorem right_trap_history_bound {remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies rightTrapReply) mixed remaining p s) : s.globals.length ≤ 1 :=
  Proofs.right_trap_history_bound h

theorem post_trap_no_reached : ¬ ReachedD (updatingReplies rightTrapReply) postTrapOnly mixed :=
  Proofs.post_trap_no_reached

theorem right_trap_no_values (s : Store Bool) (p : Values) : ¬ Outcome (updatingReplies rightTrapReply) mixed s (.values p) :=
  Proofs.right_trap_no_values s p

theorem post_trap_finish : Entry.Finishes .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed)
    (done (bump true (bump false (store mixed))) .trap) .trap :=
  Proofs.post_trap_finish

theorem mixed_trap_residual_reached : Steps .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed)
    (trapped (coreValues [.int .i32 7]) (calls [false]) (bump true (bump false (store mixed)))) :=
  Proofs.mixed_trap_residual_reached

theorem partial_prefix_step (host : HostSemantics Bool) (s : Store Bool) :
    Step .spec host (trapped (coreValues [.int .i32 7]) (calls [false]) s) (trapped [] (calls [false]) s) :=
  Proofs.partial_prefix_step host s

theorem partial_tail_step (host : HostSemantics Bool) (s : Store Bool) :
    Step .spec host (trapped (coreValues [.int .i32 7]) (calls [false]) s) (trapped (coreValues [.int .i32 7]) [] s) :=
  Proofs.partial_tail_step host s

theorem post_trap_enabled : updatingDHost rightTrapReply postTrapOnly false (bump true (bump false (store mixed))) [] .diverged :=
  Proofs.post_trap_enabled

theorem post_trap_no_divergence : ¬ Diverges .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed) :=
  Proofs.post_trap_no_divergence

theorem post_trap_observations : behavioursOf .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed) = {.traps} :=
  Proofs.post_trap_observations

theorem zero_no_reached (R : Replies) (D : Bool → Store Bool → Prop) : ¬ ReachedD R D [] :=
  Proofs.zero_no_reached R D

theorem zero_observations (D : Bool → Store Bool → Prop) :
    behavioursOf .spec (updatingDHost emptyReply D) (entry []) = {.returns []} :=
  Proofs.zero_observations D

end Silmaril.Wasm.V1.SOS.ScheduleDivergence
