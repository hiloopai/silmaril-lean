module
public import Silmaril.Wasm.V1.SOS.ScheduleDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleDivergence
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleDivergenceInstances
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleDivergence.Proofs
open Silmaril.Wasm.Execution.Core CallSchedule

theorem mixed_right_reached (reply : Bool → Store Bool → NativeResult) (q : Values)
    (he : reply false (store mixed) = .values q) : ReachedD (updatingReplies reply) rightAtOne mixed := by
  have hp : History (updatingReplies reply) mixed [true, false] q (bump false (store mixed)) :=
    .values .initial ⟨he.symm, rfl⟩
  exact ⟨true, [false], q, _, hp, rfl, rfl⟩

theorem mixed_word_pending : Steps .spec (updatingDHost wordReply rightAtOne) (entry mixed)
    (parked true [false] [.int .i32 7] (bump false (store mixed))) := by
  have hp : History (updatingReplies wordReply) mixed [true, false] [.int .i32 7] (bump false (store mixed)) :=
    .values .initial ⟨rfl, rfl⟩
  exact reached_site (updating_returned wordReply rightAtOne mixed) (updating_lookup wordReply mixed) hp

theorem mixed_word_divergence : Diverges .spec (updatingDHost wordReply rightAtOne) (entry mixed) := by
  have hp : History (updatingReplies wordReply) mixed [true, false] [.int .i32 7] (bump false (store mixed)) :=
    .values .initial ⟨rfl, rfl⟩
  exact InfiniteTrace.of_steps mixed_word_pending (site_divergence (updating_lookup wordReply mixed)
    (updating_divergence wordReply rightAtOne mixed) hp ⟨rfl, rfl⟩)

theorem mixed_word_observations : behavioursOf .spec (updatingDHost wordReply rightAtOne) (entry mixed) = {.diverges} := by
  rw [word_observations rightAtOne mixed (by decide)]
  ext b
  simp [mixed_right_reached wordReply [.int .i32 7] rfl]

theorem wrong_token_no_reached (reply : Bool → Store Bool → NativeResult) : ¬ ReachedD (updatingReplies reply) leftAtOne mixed := by
  rintro ⟨b, remaining, p, s, hp, hb, hc⟩
  rcases mixed_head_count reply hp with ⟨hhead, hlen⟩ | ⟨hhead, hlen⟩ | ⟨hhead, hlen⟩ <;> simp_all

theorem wrong_token_enabled :
    updatingDHost wordReply leftAtOne false (bump false (store mixed)) [] .diverged ∧
    ¬ updatingDHost wordReply leftAtOne true (bump false (store mixed)) [] .diverged := by
  exact ⟨⟨rfl, rfl, rfl⟩, by rintro ⟨_, h, _⟩; cases h⟩

theorem wrong_token_no_divergence : ¬ Diverges .spec (updatingDHost wordReply leftAtOne) (entry mixed) :=
  fun h => wrong_token_no_reached wordReply ((updating_divergence_iff wordReply leftAtOne mixed).mp h)

theorem wrong_token_observations : behavioursOf .spec (updatingDHost wordReply leftAtOne) (entry mixed) = ∅ := by
  rw [word_observations leftAtOne mixed (by decide)]
  ext b
  simp [wrong_token_no_reached wordReply]

theorem mixed_success_and_divergence :
    Entry.Finishes .spec (updatingDHost emptyReply rightAtOne) (entry mixed)
      (done (mixed.foldl (fun s b => bump b s) (store mixed)) (.values [])) (.values []) ∧
    Diverges .spec (updatingDHost emptyReply rightAtOne) (entry mixed) :=
  ⟨empty_finish rightAtOne mixed, (updating_divergence_iff emptyReply rightAtOne mixed).mpr (mixed_right_reached emptyReply [] rfl)⟩

theorem mixed_success_observations : behavioursOf .spec (updatingDHost emptyReply rightAtOne) (entry mixed) = {.returns [], .diverges} := by
  rw [empty_observations rightAtOne mixed]
  ext b
  simp [mixed_right_reached emptyReply [] rfl]

theorem final_only_no_reached (reply : Bool → Store Bool → NativeResult) : ¬ ReachedD (updatingReplies reply) finalOnly mixed := by
  rintro ⟨b, remaining, p, s, hp, hD⟩
  have hl := updating_history_length reply hp
  change s.globals.length = 3 at hD
  simp only [mixed, List.length_cons, List.length_nil] at hl
  omega

theorem final_only_no_divergence : ¬ Diverges .spec (updatingDHost emptyReply finalOnly) (entry mixed) :=
  fun h => final_only_no_reached emptyReply ((updating_divergence_iff emptyReply finalOnly mixed).mp h)

/-- A completed history really exists at the very store whose host relation enables D. -/
theorem final_only_inhabited :
    History (updatingReplies emptyReply) mixed [] [] (mixed.foldl (fun s b => bump b s) (store mixed)) ∧
    updatingDHost emptyReply finalOnly true (mixed.foldl (fun s b => bump b s) (store mixed)) [] .diverged :=
  ⟨count_history mixed, rfl, rfl⟩

theorem final_only_observations : behavioursOf .spec (updatingDHost emptyReply finalOnly) (entry mixed) = {.returns []} := by
  rw [empty_observations finalOnly mixed]
  ext b
  simp [final_only_no_reached emptyReply]

theorem right_trap_history_bound {remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies rightTrapReply) mixed remaining p s) : s.globals.length ≤ 1 := by
  induction h with
  | initial => change 0 ≤ 1; omega
  | @values b rest p q s t prior hr ih =>
    have hc := mixed_head_count rightTrapReply prior
    rcases hr with ⟨he, rfl⟩
    rcases hc with ⟨hb, hl⟩ | ⟨hb, hl⟩ | ⟨_, hl⟩
    · simp [bump, hl]
    · simp [rightTrapReply, hb, hl] at he
    · omega

theorem post_trap_no_reached : ¬ ReachedD (updatingReplies rightTrapReply) postTrapOnly mixed := by
  rintro ⟨b, remaining, p, s, hp, hD⟩
  have hb := right_trap_history_bound hp
  change s.globals.length = 2 at hD
  omega

theorem right_trap_no_values (s : Store Bool) (p : Values) : ¬ Outcome (updatingReplies rightTrapReply) mixed s (.values p) := by
  intro h
  cases h with
  | values hp =>
    have hb := right_trap_history_bound hp
    have hl := updating_history_length rightTrapReply hp
    simp only [mixed, List.length_nil, List.length_cons] at hl
    omega

theorem post_trap_finish : Entry.Finishes .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed)
    (done (bump true (bump false (store mixed))) .trap) .trap := by
  have hp : History (updatingReplies rightTrapReply) mixed [true, false] [.int .i32 7] (bump false (store mixed)) :=
    .values .initial ⟨rfl, rfl⟩
  exact (finishes_iff (updating_returned rightTrapReply postTrapOnly mixed) (updating_lookup rightTrapReply mixed) _ _).mpr
    ⟨_, .trap, .trap hp ⟨rfl, rfl⟩, trivial, rfl, rfl⟩

theorem mixed_trap_residual_reached : Steps .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed)
    (trapped (coreValues [.int .i32 7]) (calls [false]) (bump true (bump false (store mixed)))) := by
  have hp : History (updatingReplies rightTrapReply) mixed [true, false] [.int .i32 7] (bump false (store mixed)) :=
    .values .initial ⟨rfl, rfl⟩
  exact (entry_prefix mixed _).trans ((history_reached (updating_returned rightTrapReply postTrapOnly mixed)
    (updating_lookup rightTrapReply mixed) hp).trans (continuation_trap true _ _ _ _
      (updating_lookup rightTrapReply mixed _ _ _ _ hp) ⟨rfl, rfl, rfl⟩))

theorem partial_prefix_step (host : HostSemantics Bool) (s : Store Bool) :
    Step .spec host (trapped (coreValues [.int .i32 7]) (calls [false]) s) (trapped [] (calls [false]) s) := by
  apply Step.ctxtFrame
  apply Step.ctxtLabel
  have hb : Step .spec host ⟨s, frame, vals (coreValues [.int .i32 7]) ++ [.trap]⟩ ⟨s, frame, [.trap]⟩ :=
    Step.trapInstrs (vs := coreValues [.int .i32 7]) (rest := []) (.inl (by decide))
  simpa only [List.append_assoc, List.singleton_append, vals, List.map_nil, List.nil_append] using Sim.Step.append_right hb (calls [false])

theorem partial_tail_step (host : HostSemantics Bool) (s : Store Bool) :
    Step .spec host (trapped (coreValues [.int .i32 7]) (calls [false]) s) (trapped (coreValues [.int .i32 7]) [] s) := by
  apply Step.ctxtFrame
  apply Step.ctxtLabel
  have hb : Step .spec host ⟨s, frame, .trap :: calls [false]⟩ ⟨s, frame, [.trap]⟩ :=
    Step.trapInstrs (vs := []) (rest := calls [false]) (.inr (by decide))
  exact Sim.Step.vals_left hb (coreValues [.int .i32 7])

theorem post_trap_enabled : updatingDHost rightTrapReply postTrapOnly false (bump true (bump false (store mixed))) [] .diverged :=
  ⟨rfl, rfl⟩

theorem post_trap_no_divergence : ¬ Diverges .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed) :=
  fun h => post_trap_no_reached ((updating_divergence_iff rightTrapReply postTrapOnly mixed).mp h)

theorem post_trap_observations : behavioursOf .spec (updatingDHost rightTrapReply postTrapOnly) (entry mixed) = {.traps} := by
  rw [updating_observations rightTrapReply postTrapOnly mixed]
  ext b
  constructor
  · rintro (⟨_, hb⟩ | ⟨⟨s, hs⟩, _⟩ | ⟨hd, _⟩)
    · exact hb
    · exact False.elim (right_trap_no_values s [] hs)
    · exact False.elim (post_trap_no_reached hd)
  · intro hb
    have hp : History (updatingReplies rightTrapReply) mixed [true, false] [.int .i32 7] (bump false (store mixed)) :=
      .values .initial ⟨rfl, rfl⟩
    exact .inl ⟨⟨_, .trap hp ⟨rfl, rfl⟩⟩, hb⟩

theorem zero_no_reached (R : Replies) (D : Bool → Store Bool → Prop) : ¬ ReachedD R D [] := by
  rintro ⟨b, remaining, p, s, hp, _⟩
  obtain ⟨pre, he⟩ := segment_suffix hp
  simp at he

theorem zero_observations (D : Bool → Store Bool → Prop) :
    behavioursOf .spec (updatingDHost emptyReply D) (entry []) = {.returns []} := by
  rw [empty_observations D []]
  ext b
  simp [zero_no_reached]
end Silmaril.Wasm.V1.SOS.ScheduleDivergence.Proofs
