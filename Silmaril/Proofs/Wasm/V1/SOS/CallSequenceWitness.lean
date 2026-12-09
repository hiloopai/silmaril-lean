module
public import Silmaril.Wasm.V1.SOS.CallSequence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceAdmission
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceContinuation
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceEntry
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceTerminal
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSequence.Proofs
open Silmaril.Wasm.Execution.Core

theorem updating_adequate (reply : Store Unit → NativeResult) (n : Nat) :
    Adequate (updatingHost reply) (updatingReplies reply) n := by
  intro k p s hp t r
  constructor
  · rintro ⟨_, he⟩
    cases he
    exact ⟨reply s, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩

theorem updating_history_funcs (reply : Store Unit → NativeResult) {n k : Nat} {p : Values} {s : Store Unit}
    (h : History (updatingReplies reply) n k p s) : s.funcs = (store n).funcs := by
  induction h with
  | initial => rfl
  | values _ hr ih =>
    rcases hr with ⟨_, rfl⟩
    exact ih

theorem updating_lookup (reply : Store Unit → NativeResult) (n : Nat) : Lookup (updatingReplies reply) n := by
  apply lookup_of_after
  intro k p s q t hp hr hk
  rcases hr with ⟨_, rfl⟩
  change s.funcs[0]? = _
  rw [updating_history_funcs reply hp]
  rfl

/-- A segment of i actual empty replies composes from any numeric prefix and current store. -/
theorem count_segment (i k : Nat) (p : Values) (s : Store Unit) :
    Segment (updatingReplies emptyReply) (k + i) p s k p ((bump^[i]) s) := by
  induction i generalizing k with
  | zero => exact .initial
  | succ i ih =>
    have he : k + (i + 1) = (k + 1) + i := by omega
    rw [he]
    simpa [Function.iterate_succ_apply'] using
      (Segment.values (ih (k + 1)) (show updatingReplies emptyReply ((bump^[i]) s) (.values []) (bump ((bump^[i]) s)) from ⟨rfl, rfl⟩))

theorem count_history (n : Nat) : History (updatingReplies emptyReply) n 0 [] ((bump^[n]) (store n)) := by
  simpa only [Nat.zero_add] using count_segment n 0 [] (store n)

theorem count_finish (n : Nat) :
    Entry.Finishes .spec (updatingHost emptyReply) (entry n) (done ((bump^[n]) (store n)) (.values [])) (.values []) :=
  (finishes_iff (updating_adequate emptyReply n) (updating_lookup emptyReply n) _ _).mpr
    ⟨_, .values [], .values (count_history n), rfl, rfl, rfl⟩

theorem count_globals (n : Nat) : ((bump^[n]) (store n)).globals = List.replicate n HostMutation.global.toCore := by
  have aux : ∀ i (s : Store Unit), ((bump^[i]) s).globals = s.globals ++ List.replicate i HostMutation.global.toCore := by
    intro i
    induction i with
    | zero => intro s; simp
    | succ i ih =>
      intro s
      rw [Function.iterate_succ_apply, ih]
      simp [bump, List.replicate_succ, List.append_assoc]
  have hg : (store n).globals = [] := rfl
  simpa only [hg, List.nil_append] using aux n (store n)

theorem three_second_seen : Steps .spec (updatingHost wordReply) (entry 3)
    (parked 1 [.int .i32 7] (bump (store 3))) := by
  have hp : History (updatingReplies wordReply) 3 2 [.int .i32 7] (bump (store 3)) :=
    .values .initial ⟨rfl, rfl⟩
  have hs := history_reached (updating_adequate wordReply 3) (updating_lookup wordReply 3) hp
  exact (entry_prefix 3 _).trans (hs.trans (Relation.ReflTransGen.single
    (call_continuation_step _ _ _ (updating_lookup wordReply 3 _ _ _ hp))))

theorem three_third_seen : Steps .spec (updatingHost wordReply) (entry 3)
    (parked 0 [.int .i32 7, .int .i32 8] (bump (bump (store 3)))) := by
  have h₁ : History (updatingReplies wordReply) 3 2 [.int .i32 7] (bump (store 3)) :=
    .values .initial ⟨rfl, rfl⟩
  have h₂ : History (updatingReplies wordReply) 3 1 [.int .i32 7, .int .i32 8] (bump (bump (store 3))) :=
    .values h₁ ⟨rfl, rfl⟩
  have hs := history_reached (updating_adequate wordReply 3) (updating_lookup wordReply 3) h₂
  exact (entry_prefix 3 _).trans (hs.trans (Relation.ReflTransGen.single
    (call_continuation_step _ _ _ (updating_lookup wordReply 3 _ _ _ h₂))))

theorem three_numeric_blocked :
    Steps .spec (updatingHost wordReply) (entry 3)
      (resultFrame (bump (bump (bump (store 3)))) (.values [.int .i32 7, .int .i32 8, .int .i32 9])) ∧
    Terminal (updatingHost wordReply)
      (resultFrame (bump (bump (bump (store 3)))) (.values [.int .i32 7, .int .i32 8, .int .i32 9])) := by
  have h₁ : History (updatingReplies wordReply) 3 2 [.int .i32 7] (bump (store 3)) :=
    .values .initial ⟨rfl, rfl⟩
  have h₂ : History (updatingReplies wordReply) 3 1 [.int .i32 7, .int .i32 8] (bump (bump (store 3))) :=
    .values h₁ ⟨rfl, rfl⟩
  have h₃ : History (updatingReplies wordReply) 3 0 [.int .i32 7, .int .i32 8, .int .i32 9] (bump (bump (bump (store 3)))) :=
    .values h₂ ⟨rfl, rfl⟩
  exact (entry_terminal_cases (updating_adequate wordReply 3) (updating_lookup wordReply 3) _).mpr
    (.inr (.inl ⟨_, _, h₃, by decide, rfl⟩))
theorem word_history_length {n k : Nat} {p : Values} {s : Store Unit}
    (h : History (updatingReplies wordReply) n k p s) : p.length + k = n := by
  induction h with
  | initial => simp
  | @values k p q s t prior hr ih =>
    have hq : q.length = 1 := by
      have he := hr.1
      change Silmaril.Wasm.Execution.Runtime.Result.values q = .values _ at he
      have hv := Silmaril.Wasm.Execution.Runtime.Result.values.inj he
      rw [hv]; rfl
    simp only [List.length_append]
    omega

theorem word_no_finish (n : Nat) (hn : 0 < n) (d : Config Unit) (res : Result) :
    ¬ Entry.Finishes .spec (updatingHost wordReply) (entry n) d res := by
  intro hf
  obtain ⟨t, r, hr, hv, _, _⟩ := (finishes_iff (updating_adequate wordReply n) (updating_lookup wordReply n) d res).mp hf
  cases hr with
  | values history =>
    have hl := word_history_length history
    change _ = [] at hv
    rw [hv] at hl
    simp at hl
    omega
  | trap history reply => cases reply.1

/-- The third host call traps and clears [7,8], discarding k remaining calls. -/
theorem third_trap_finish (k : Nat) :
    Entry.Finishes .spec (updatingHost thirdTrapReply) (entry (k + 3))
      (done (bump (bump (bump (store (k + 3))))) .trap) .trap := by
  have h₁ : History (updatingReplies thirdTrapReply) (k + 3) (k + 2) [.int .i32 7] (bump (store (k + 3))) :=
    .values .initial ⟨rfl, rfl⟩
  have h₂ : History (updatingReplies thirdTrapReply) (k + 3) (k + 1) [.int .i32 7, .int .i32 8]
      (bump (bump (store (k + 3)))) := .values h₁ ⟨rfl, rfl⟩
  exact (finishes_iff (updating_adequate thirdTrapReply (k + 3)) (updating_lookup thirdTrapReply (k + 3)) _ _).mpr
    ⟨_, .trap, .trap h₂ ⟨rfl, rfl⟩, trivial, rfl, rfl⟩
end Silmaril.Wasm.V1.SOS.CallSequence.Proofs
