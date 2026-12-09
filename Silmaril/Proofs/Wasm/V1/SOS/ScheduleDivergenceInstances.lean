module
public import Silmaril.Wasm.V1.SOS.ScheduleDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleDivergence
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleDivergence.Proofs
open Silmaril.Wasm.Execution.Core CallSchedule

theorem updating_returned (reply : Bool → Store Bool → NativeResult) (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    Adequate (updatingDHost reply D) (updatingReplies reply) schedule := by
  intro b remaining p s hp t r
  constructor
  · rintro ⟨_, rfl, rfl⟩
    exact ⟨reply b s, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

theorem updating_divergence (reply : Bool → Store Bool → NativeResult) (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    DivergenceAdequate (updatingDHost reply D) (updatingReplies reply) D schedule := by
  intro b remaining p s hp
  simp [updatingDHost]

theorem updating_divergence_iff (reply : Bool → Store Bool → NativeResult) (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    Diverges .spec (updatingDHost reply D) (entry schedule) ↔ ReachedD (updatingReplies reply) D schedule :=
  divergence_iff (updating_returned reply D schedule) (updating_lookup reply schedule) (updating_divergence reply D schedule)

theorem updating_observations (reply : Bool → Store Bool → NativeResult) (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    behavioursOf .spec (updatingDHost reply D) (entry schedule) = {b |
      ((∃ t, Outcome (updatingReplies reply) schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome (updatingReplies reply) schedule t (.values [])) ∧ b = .returns []) ∨
      (ReachedD (updatingReplies reply) D schedule ∧ b = .diverges)} :=
  observations (updating_returned reply D schedule) (updating_lookup reply schedule) (updating_divergence reply D schedule)

theorem updating_history_length (reply : Bool → Store Bool → NativeResult)
    {schedule remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies reply) schedule remaining p s) : s.globals.length + remaining.length = schedule.length := by
  induction h with
  | initial => exact Nat.zero_add _
  | @values b rest p q s t prior hr ih =>
    rcases hr with ⟨_, rfl⟩
    simp only [bump, List.length_append, List.length_cons, List.length_nil] at *
    omega

/-- This list-order fact pairs each actually pending token with its received count. -/
theorem mixed_head_count (reply : Bool → Store Bool → NativeResult) {b : Bool} {remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies reply) mixed (b :: remaining) p s) :
    (b = false ∧ s.globals.length = 0) ∨ (b = true ∧ s.globals.length = 1) ∨ (b = false ∧ s.globals.length = 2) := by
  have hl := updating_history_length reply h
  obtain ⟨pre, he⟩ := segment_suffix h
  cases pre with
  | nil =>
    simp [mixed] at he
    obtain ⟨rfl, rfl⟩ := he
    exact .inl ⟨rfl, by simpa [mixed] using hl⟩
  | cons a pre =>
    cases pre with
    | nil =>
      simp [mixed] at he
      obtain ⟨_, rfl, rfl⟩ := he
      exact .inr (.inl ⟨rfl, by simpa [mixed] using hl⟩)
    | cons c pre =>
      cases pre with
      | nil =>
        simp [mixed] at he
        obtain ⟨_, _, rfl, rfl⟩ := he
        exact .inr (.inr ⟨rfl, by simpa [mixed] using hl⟩)
      | cons d tail =>
        have hx := congrArg List.length he
        simp [mixed] at hx

/-- Pure word replies have no finite observation even when D is independently added. -/
theorem word_no_finite (D : Bool → Store Bool → Prop) (schedule : List Bool) (hne : schedule ≠ []) (d : Config Bool) (r : Result) :
    ¬ Entry.Finishes .spec (updatingDHost wordReply D) (entry schedule) d r := by
  intro hf
  exact word_no_finish schedule hne d r ((finishes_iff (updating_adequate wordReply schedule) (updating_lookup wordReply schedule) d r).mpr
    ((finishes_iff (updating_returned wordReply D schedule) (updating_lookup wordReply schedule) d r).mp hf))

theorem word_observations (D : Bool → Store Bool → Prop) (schedule : List Bool) (hne : schedule ≠ []) :
    behavioursOf .spec (updatingDHost wordReply D) (entry schedule) =
      {b | b = .diverges ∧ ReachedD (updatingReplies wordReply) D schedule} := by
  apply Set.ext
  intro b
  constructor
  · rintro (⟨d, r, hs, hc, _⟩ | ⟨hb, hD⟩)
    · exact False.elim (word_no_finite D schedule hne d r ⟨hs, hc⟩)
    · exact ⟨hb, (updating_divergence_iff wordReply D schedule).mp hD⟩
  · rintro ⟨rfl, hD⟩
    exact .inr ⟨rfl, (updating_divergence_iff wordReply D schedule).mpr hD⟩

theorem empty_history_values {schedule remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies emptyReply) schedule remaining p s) : p = [] := by
  induction h with
  | initial => rfl
  | values _ hr ih =>
    have hq := Silmaril.Wasm.Execution.Runtime.Result.values.inj hr.1
    simpa only [hq, List.append_nil] using ih

theorem empty_outcome_result {schedule : List Bool} {s : Store Bool} {r : NativeResult}
    (h : Outcome (updatingReplies emptyReply) schedule s r) : r = .values [] := by
  cases h with
  | values hh => rw [empty_history_values hh]
  | trap _ hr => cases hr.1

theorem empty_finish (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    Entry.Finishes .spec (updatingDHost emptyReply D) (entry schedule)
      (done (schedule.foldl (fun s b => bump b s) (store schedule)) (.values [])) (.values []) :=
  (finishes_iff (updating_returned emptyReply D schedule) (updating_lookup emptyReply schedule) _ _).mpr
    ⟨_, .values [], .values (count_history schedule), rfl, rfl, rfl⟩

theorem empty_observations (D : Bool → Store Bool → Prop) (schedule : List Bool) :
    behavioursOf .spec (updatingDHost emptyReply D) (entry schedule) =
      {b | b = .returns [] ∨ (b = .diverges ∧ ReachedD (updatingReplies emptyReply) D schedule)} := by
  apply Set.ext
  intro b
  rw [behaviour_iff (updating_returned emptyReply D schedule) (updating_lookup emptyReply schedule) (updating_divergence emptyReply D schedule)]
  constructor
  · rintro (⟨t, r, hr, _, hb⟩ | hD)
    · rw [empty_outcome_result hr] at hb
      exact .inl hb
    · exact .inr hD
  · rintro (rfl | hD)
    · exact .inl ⟨_, .values [], .values (count_history schedule), rfl, rfl⟩
    · exact .inr hD
end Silmaril.Wasm.V1.SOS.ScheduleDivergence.Proofs
