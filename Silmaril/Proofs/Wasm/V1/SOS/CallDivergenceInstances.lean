module
public import Silmaril.Wasm.V1.SOS.CallDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallDivergence
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallDivergence.Proofs
open Silmaril.Wasm.Execution.Core CallSequence

theorem updatingD_adequate (reply : Store Unit → NativeResult) (D : Store Unit → Prop) (n : Nat) :
    Adequate (updatingDHost reply D) (updatingReplies reply) n := by
  intro k p s hp t r
  constructor
  · rintro (⟨_, he⟩ | ⟨_, he, _⟩)
    · cases he; exact ⟨reply s, ⟨rfl, rfl⟩, rfl⟩
    · cases he
  · rintro ⟨q, ⟨rfl, rfl⟩, rfl⟩
    exact .inl ⟨rfl, rfl⟩

theorem updatingD_divergence (reply : Store Unit → NativeResult) (D : Store Unit → Prop) (n : Nat) :
    DivergenceAdequate (updatingDHost reply D) (updatingReplies reply) D n := by
  intro k p s hp
  constructor
  · rintro (⟨_, he⟩ | ⟨_, _, hD⟩)
    · cases he
    · exact hD
  · intro hD; exact .inr ⟨rfl, rfl, hD⟩

theorem updating_history_count (reply : Store Unit → NativeResult) {n k : Nat} {p : Values} {s : Store Unit}
    (h : History (updatingReplies reply) n k p s) : s.globals.length + k = n := by
  induction h with
  | initial =>
    have hh : (store n).globals.length = 0 := rfl
    simp only [hh, Nat.zero_add]
  | @values k p q s t prior hr ih =>
    rcases hr with ⟨_, rfl⟩
    simp only [bump, List.length_append, List.length_singleton]
    omega

theorem third_trap_history_bound {n k : Nat} {p : Values} {s : Store Unit}
    (h : History (updatingReplies thirdTrapReply) n k p s) : s.globals.length ≤ 2 := by
  induction h with
  | initial =>
    have hh : (store n).globals.length = 0 := rfl
    rw [hh]; omega
  | @values k p q s t prior hr ih =>
    rcases hr with ⟨he, rfl⟩
    by_cases h2 : s.globals.length = 2
    · simp only [thirdTrapReply, h2, ite_true] at he
      cases he
    · simp only [bump, List.length_append, List.length_singleton]
      omega

theorem reached_zero (R : Replies) (D : Store Unit → Prop) : ¬ ReachedD R D 0 := by
  rintro ⟨k, p, s, hp, _⟩
  have hb := segment_remaining_le hp
  omega

theorem outcome_zero {R : Replies} {t : Store Unit} {r : NativeResult} :
    Outcome R 0 t r ↔ t = store 0 ∧ r = .values [] := by
  constructor
  · intro h
    cases h with
    | values history =>
      cases history with
      | initial => exact ⟨rfl, rfl⟩
      | values prior _ => have hb := segment_remaining_le prior; omega
    | trap history _ => have hb := segment_remaining_le history; omega
  · rintro ⟨rfl, rfl⟩; exact .values .initial

theorem zero_behaviours (host : HostSemantics Unit) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (entry 0) ↔ b = .returns [] := by
  have ha : Adequate host (fun _ _ _ => False) 0 := by
    intro k p s hp t r
    have hb := segment_remaining_le hp
    omega
  have hl : Lookup (fun _ _ _ => False) 0 := by
    intro k p s hp
    have hb := segment_remaining_le hp
    omega
  have hd : DivergenceAdequate host (fun _ _ _ => False) (fun _ => False) 0 := by
    intro k p s hp
    have hb := segment_remaining_le hp
    omega
  rw [behaviour_cases ha hl hd b]
  simp [outcome_zero, reached_zero]

theorem empty_behaviours (D : Store Unit → Prop) (n : Nat) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (updatingDHost emptyReply D) (entry n) ↔
      b = .returns [] ∨ (b = .diverges ∧ ReachedD (updatingReplies emptyReply) D n) := by
  rw [behaviour_cases (updatingD_adequate emptyReply D n) (updating_lookup emptyReply n) (updatingD_divergence emptyReply D n) b]
  have htrap : ¬ ∃ t, Outcome (updatingReplies emptyReply) n t .trap := by
    rintro ⟨t, h⟩
    cases h with
    | trap _ reply => cases reply.1
  have hvals : ∃ t, Outcome (updatingReplies emptyReply) n t (.values []) := ⟨_, .values (count_history n)⟩
  simp only [htrap, false_and, hvals, true_and, false_or]
  tauto

theorem word_behaviours (D : Store Unit → Prop) (n : Nat) (hn : 0 < n) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (updatingDHost wordReply D) (entry n) ↔
      b = .diverges ∧ ReachedD (updatingReplies wordReply) D n := by
  rw [behaviour_iff (updatingD_adequate wordReply D n) (updating_lookup wordReply n) (updatingD_divergence wordReply D n) b]
  have hfinite : ¬ ∃ t r, Outcome (updatingReplies wordReply) n t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour := by
    rintro ⟨t, r, hr, hv, _⟩
    exact word_no_finish n hn _ _ ((finishes_iff (updating_adequate wordReply n) (updating_lookup wordReply n) _ _).mpr
      ⟨t, r, hr, hv, rfl, rfl⟩)
  simp only [hfinite, false_or]
theorem final_only_unreached (reply : Store Unit → NativeResult) (n : Nat) :
    ¬ ReachedD (updatingReplies reply) (fun s => s.globals.length = n) n := by
  rintro ⟨k, p, s, hp, hD⟩
  have hc := updating_history_count reply hp
  omega

theorem fourth_after_trap_unreached (n : Nat) :
    ¬ ReachedD (updatingReplies thirdTrapReply) (fun s => s.globals.length = 3) n := by
  rintro ⟨k, p, s, hp, hD⟩
  have hb := third_trap_history_bound hp
  omega

theorem third_site_divergence :
    Diverges .spec (updatingDHost wordReply (fun s => s.globals.length = 2)) (entry 3) := by
  have h₁ : History (updatingReplies wordReply) 3 2 [.int .i32 7] (bump (store 3)) :=
    .values .initial ⟨rfl, rfl⟩
  have h₂ : History (updatingReplies wordReply) 3 1 [.int .i32 7, .int .i32 8] (bump (bump (store 3))) :=
    .values h₁ ⟨rfl, rfl⟩
  exact (divergence_iff (updatingD_adequate wordReply _ 3) (updating_lookup wordReply 3)
    (updatingD_divergence wordReply _ 3)).mpr ⟨0, _, _, h₂, rfl⟩

theorem fourth_trap_observations (b : Behaviour Val) :
    b ∈ behavioursOf .spec (updatingDHost thirdTrapReply (fun s => s.globals.length = 3)) (entry 4) ↔ b = .traps := by
  rw [behaviour_cases (updatingD_adequate thirdTrapReply _ 4) (updating_lookup thirdTrapReply 4)
    (updatingD_divergence thirdTrapReply _ 4) b]
  have hno := fourth_after_trap_unreached 4
  have hvals : ¬ ∃ t, Outcome (updatingReplies thirdTrapReply) 4 t (.values []) := by
    rintro ⟨t, h⟩
    cases h with
    | values history =>
      have hc := updating_history_count thirdTrapReply history
      have hb := third_trap_history_bound history
      omega
  have htrap : ∃ t, Outcome (updatingReplies thirdTrapReply) 4 t .trap := by
    obtain ⟨t, r, hr, _, _, he⟩ := (finishes_iff (updating_adequate thirdTrapReply 4) (updating_lookup thirdTrapReply 4) _ _).mp
      (third_trap_finish 1)
    cases r with
    | trap => exact ⟨t, hr⟩
    | values p => cases he
  simp only [htrap, true_and, hvals, false_and, hno, or_false]
theorem updatingD_false (reply : Store Unit → NativeResult) :
    updatingDHost reply (fun _ => False) = updatingHost reply := by
  funext h s args out
  apply propext
  simp [updatingDHost]

theorem empty_observations (n : Nat) :
    behavioursOf .spec (updatingHost emptyReply) (entry n) = {.returns []} := by
  rw [← updatingD_false emptyReply]
  ext b
  rw [empty_behaviours]
  simp [ReachedD]

theorem word_observations (n : Nat) (hn : 0 < n) :
    behavioursOf .spec (updatingHost wordReply) (entry n) = ∅ := by
  rw [← updatingD_false wordReply]
  ext b
  rw [word_behaviours _ n hn]
  simp [ReachedD]
end Silmaril.Wasm.V1.SOS.CallDivergence.Proofs
