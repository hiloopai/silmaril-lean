module
public import Silmaril.Wasm.V1.SOS.CallSchedule.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleEntry
import Silmaril.Proofs.Wasm.V1.SOS.CallSchedule
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleContinuation
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleExit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
open Silmaril.Wasm.Execution.Core

theorem zero_finish (host : HostSemantics Bool) :
    Entry.Finishes .spec host (entry []) (done (store []) (.values [])) (.values []) := by
  refine ⟨(entry_prefix [] host).trans (Relation.ReflTransGen.head (body_nil_step [] _) ?_), rfl⟩
  exact Relation.ReflTransGen.single ((frame_step_iff _ _ _).mpr ⟨rfl, rfl⟩)

theorem updating_adequate (reply : Bool → Store Bool → NativeResult) (schedule : List Bool) :
    Adequate (updatingHost reply) (updatingReplies reply) schedule := by
  intro b rest p s hp t r
  constructor
  · rintro ⟨_, he⟩
    cases he
    exact ⟨reply b s, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩

theorem updating_history_funcs (reply : Bool → Store Bool → NativeResult)
    {schedule remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies reply) schedule remaining p s) : s.funcs = (store schedule).funcs := by
  induction h with
  | initial => rfl
  | values _ hr ih => rcases hr with ⟨_, rfl⟩; exact ih

theorem updating_lookup (reply : Bool → Store Bool → NativeResult) (schedule : List Bool) :
    Lookup (updatingReplies reply) schedule := by
  intro b rest p s hp
  rw [updating_history_funcs reply hp]
  cases b <;> rfl

theorem count_segment (part remaining : List Bool) (p : Values) (s : Store Bool) :
    Segment (updatingReplies emptyReply) (part ++ remaining) p s remaining p
      (part.foldl (fun s b => bump b s) s) := by
  induction part generalizing s with
  | nil => exact .initial
  | cons b part ih =>
    have first : Segment (updatingReplies emptyReply) (b :: part ++ remaining) p s
        (part ++ remaining) p (bump b s) := by
      simpa only [List.append_nil, List.cons_append] using
        (Segment.values Segment.initial (show updatingReplies emptyReply b s (.values []) (bump b s) from ⟨rfl, rfl⟩))
    exact segment_trans first (ih (bump b s))

theorem count_history (schedule : List Bool) : History (updatingReplies emptyReply) schedule [] []
    (schedule.foldl (fun s b => bump b s) (store schedule)) := by
  simpa only [List.append_nil] using count_segment schedule [] [] (store schedule)

theorem count_finish (schedule : List Bool) :
    Entry.Finishes .spec (updatingHost emptyReply) (entry schedule)
      (done (schedule.foldl (fun s b => bump b s) (store schedule)) (.values [])) (.values []) :=
  (finishes_iff (updating_adequate emptyReply schedule) (updating_lookup emptyReply schedule) _ _).mpr
    ⟨_, .values [], .values (count_history schedule), rfl, rfl, rfl⟩

theorem count_globals (schedule : List Bool) :
    (schedule.foldl (fun s b => bump b s) (store schedule)).globals = schedule.map global := by
  have aux : ∀ (remaining : List Bool) (s : Store Bool),
      (remaining.foldl (fun s b => bump b s) s).globals = s.globals ++ remaining.map global := by
    intro remaining
    induction remaining with
    | nil => intro s; simp
    | cons b rest ih => intro s; simpa [bump, List.append_assoc] using ih (bump b s)
  exact aux schedule (store schedule)

theorem mixed_second_seen : Steps .spec (updatingHost wordReply) (entry mixed)
    (parked true [false] [.int .i32 7] (bump false (store mixed))) := by
  have hp : History (updatingReplies wordReply) mixed [true, false] [.int .i32 7] (bump false (store mixed)) :=
    .values .initial ⟨rfl, rfl⟩
  have hs := history_reached (updating_adequate wordReply mixed) (updating_lookup wordReply mixed) hp
  exact (entry_prefix mixed _).trans (hs.trans (Relation.ReflTransGen.single
    (call_continuation_step true _ _ _ (updating_lookup wordReply mixed _ _ _ _ hp))))

theorem mixed_second_reply :
    (bump false (store mixed)).globals = [global false] ∧
    updatingHost wordReply true (bump false (store mixed)) []
      (.returned (bump true (bump false (store mixed))) (.values (coreValues [.int .i32 101]))) :=
  ⟨rfl, rfl, rfl⟩

theorem mixed_word_history : History (updatingReplies wordReply) mixed []
    [.int .i32 7, .int .i32 101, .int .i32 9] (bump false (bump true (bump false (store mixed)))) := by
  have h₁ : History (updatingReplies wordReply) mixed [true, false] [.int .i32 7] (bump false (store mixed)) :=
    .values .initial ⟨rfl, rfl⟩
  have h₂ : History (updatingReplies wordReply) mixed [false] [.int .i32 7, .int .i32 101]
      (bump true (bump false (store mixed))) := .values h₁ ⟨rfl, rfl⟩
  exact .values h₂ ⟨rfl, rfl⟩

theorem frame_terminal_iff (host : HostSemantics Bool) (s : Store Bool) (r : NativeResult) :
    Terminal host (resultFrame s r) ↔ ¬ CallerStart.VoidResult r := by
  constructor
  · intro h hv
    exact h _ ((frame_step_iff s r _).mpr ⟨hv, rfl⟩)
  · intro h d hs
    exact h ((frame_step_iff s r d).mp hs).1

theorem mixed_word_frame : Steps .spec (updatingHost wordReply) (entry mixed)
    (resultFrame (bump false (bump true (bump false (store mixed)))) (.values [.int .i32 7, .int .i32 101, .int .i32 9])) ∧
    Terminal (updatingHost wordReply)
    (resultFrame (bump false (bump true (bump false (store mixed)))) (.values [.int .i32 7, .int .i32 101, .int .i32 9])) := by
  exact ⟨(entry_prefix mixed _).trans (outcome_frame (updating_adequate wordReply mixed)
    (updating_lookup wordReply mixed) (.values mixed_word_history)), (frame_terminal_iff _ _ _).mpr (by intro h; cases h)⟩

theorem word_history_length {schedule remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies wordReply) schedule remaining p s) : p.length + remaining.length = schedule.length := by
  induction h with
  | initial => simp
  | @values b rest p q s t prior hr ih =>
    have hq : q.length = 1 := by
      have he := hr.1
      change Silmaril.Wasm.Execution.Runtime.Result.values q = .values _ at he
      rw [Silmaril.Wasm.Execution.Runtime.Result.values.inj he]
      rfl
    simp only [List.length_append, List.length_cons] at *
    omega

theorem word_no_finish (schedule : List Bool) (hne : schedule ≠ []) (d : Config Bool) (res : Result) :
    ¬ Entry.Finishes .spec (updatingHost wordReply) (entry schedule) d res := by
  intro hf
  obtain ⟨t, r, hr, hv, _, _⟩ := (finishes_iff (updating_adequate wordReply schedule) (updating_lookup wordReply schedule) d res).mp hf
  cases hr with
  | values history =>
    have hl := word_history_length history
    change _ = [] at hv
    rw [hv] at hl
    exact hne (List.length_eq_zero_iff.mp (by simpa using hl.symm))
  | trap _ reply => cases reply.1

theorem mixed_trap_finish : Entry.Finishes .spec (updatingHost rightTrapReply) (entry mixed)
    (done (bump true (bump false (store mixed))) .trap) .trap := by
  have hp : History (updatingReplies rightTrapReply) mixed [true, false] [.int .i32 7] (bump false (store mixed)) :=
    .values .initial ⟨rfl, rfl⟩
  exact (finishes_iff (updating_adequate rightTrapReply mixed) (updating_lookup rightTrapReply mixed) _ _).mpr
    ⟨_, .trap, .trap hp ⟨rfl, rfl⟩, trivial, rfl, rfl⟩

theorem parked_terminal_iff {host : HostSemantics Bool} {R : Replies} {schedule : List Bool}
    (ha : Adequate host R schedule) (hl : Lookup R schedule)
    (b : Bool) (remaining : List Bool) (p : Values) (s : Store Bool) (hp : History R schedule (b :: remaining) p s) :
    Terminal host (parked b remaining p s) ↔ (∀ r t, ¬ R b s r t) ∧ ¬ host b s [] .diverged := by
  constructor
  · intro h
    constructor
    · intro r t hr
      cases r with
      | values q => exact h _ ((parked_step_iff ha hl b remaining p s hp _).mpr (.inl ⟨q, t, hr, rfl⟩))
      | trap => exact h _ ((parked_step_iff ha hl b remaining p s hp _).mpr (.inr (.inl ⟨t, hr, rfl⟩)))
    · intro hd
      exact h _ ((parked_step_iff ha hl b remaining p s hp _).mpr (.inr (.inr ⟨hd, rfl⟩)))
  · rintro ⟨hr, hd⟩ d hs
    rcases (parked_step_iff ha hl b remaining p s hp d).mp hs with ⟨q, t, hq, _⟩ | ⟨t, ht, _⟩ | ⟨hh, _⟩
    · exact hr _ _ hq
    · exact hr _ _ ht
    · exact hd hh

/-- Next-callee-only lookup really allows losing identities that are not pending. -/
theorem switched_mixed_finish : Entry.Finishes .spec switchHost (entry mixed)
    (done (switchStore false (switchStore true (switchStore false (store mixed)))) (.values [])) (.values []) := by
  have first := continuation_values (host := switchHost) false (store mixed) (switchStore false (store mixed)) [] [] (calls [true, false]) rfl ⟨rfl, rfl⟩
  have second := continuation_values (host := switchHost) true (switchStore false (store mixed))
    (switchStore true (switchStore false (store mixed))) [] [] (calls [false]) rfl ⟨rfl, rfl⟩
  have third := continuation_values (host := switchHost) false (switchStore true (switchStore false (store mixed)))
    (switchStore false (switchStore true (switchStore false (store mixed)))) [] [] [] rfl ⟨rfl, rfl⟩
  refine ⟨(entry_prefix mixed switchHost).trans (first.trans (second.trans (third.trans ?_))), rfl⟩
  exact Relation.ReflTransGen.head (body_nil_step _ _) (Relation.ReflTransGen.single
    ((frame_step_iff _ _ _).mpr ⟨rfl, rfl⟩))

theorem switched_next_not_all :
    (switchStore false (store mixed)).funcs[1]? = some (hostFunction true) ∧
    (switchStore false (store mixed)).funcs[0]? ≠ some (hostFunction false) ∧
    (switchStore true (switchStore false (store mixed))).funcs[0]? = some (hostFunction false) ∧
    (switchStore true (switchStore false (store mixed))).funcs[1]? = none ∧
    (switchStore false (switchStore true (switchStore false (store mixed)))).funcs = [] := by
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  intro h
  change some (hostFunction true) = some (hostFunction false) at h
  have hc := congrArg FuncInst.code (Option.some.inj h)
  cases hc
end Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
