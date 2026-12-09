module
public import Silmaril.Wasm.V1.SOS.CallSchedule.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleContinuation
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleExit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Bool} {R : Replies} {schedule : List Bool}

theorem next (ha : Adequate host R schedule) (hl : Lookup R schedule) {a : Control} {d : Config Bool}
    (hp : Admitted R schedule a) (hs : Step .spec host (config a) d) :
    ∃ b, d = config b ∧ Admitted R schedule b := by
  cases a with
  | body remaining p s =>
    cases remaining with
    | nil => exact ⟨.frame s (.values p), body_nil_inv p s hs, .values hp⟩
    | cons b rest => exact ⟨.parked b rest p s, body_call_inv b rest p s (hl _ _ _ _ hp) hs, hp⟩
  | parked b remaining p s =>
    rcases (parked_step_iff ha hl b remaining p s hp d).mp hs with ⟨q, t, hq, he⟩ | ⟨t, ht, he⟩ | ⟨_, he⟩
    · exact ⟨.body remaining (p ++ q) t, he, .values hp hq⟩
    · exact ⟨.trapped (coreValues p) (calls remaining) t, he, .trap hp ht⟩
    · exact ⟨.parked b remaining p s, he, hp⟩
  | trapped w tail t =>
    rcases trapped_inv w tail t hs with ⟨u, rest, he⟩ | he
    · exact ⟨.trapped u rest t, he, hp⟩
    · exact ⟨.frame t .trap, he, hp⟩
  | frame t r =>
    obtain ⟨hv, he⟩ := (frame_step_iff t r _).mp hs
    exact ⟨.done t r, he, hp, hv⟩
  | done t r => exact False.elim (Step.result_stuck r.toCore hs)

theorem reachable (ha : Adequate host R schedule) (hl : Lookup R schedule) {d : Config Bool}
    (hs : Steps .spec host (body schedule [] (store schedule)) d) : ∃ a, d = config a ∧ Admitted R schedule a := by
  induction hs with
  | refl => exact ⟨.body schedule [] (store schedule), rfl, .initial⟩
  | tail _ hs ih =>
    obtain ⟨a, rfl, hp⟩ := ih
    exact next ha hl hp hs

theorem result_control {a : Control} {res : Result} (hc : (config a).code = res.toAdmin) :
    ∃ t r, a = .done t r ∧ res = r.toCore := by
  cases a with
  | done t r => exact ⟨t, r, rfl, (HostTransport.result_admin_inj hc).symm⟩
  | body remaining p s | parked b remaining p s | trapped w tail t | frame t r =>
    have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
    cases res <;> simp [config, body, parked, trapped, resultFrame, wrap, Result.toAdmin,
      Silmaril.Wasm.SingleThreaded.Det.fnv_vals, Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

theorem outcome_frame (ha : Adequate host R schedule) (hl : Lookup R schedule) {t : Store Bool} {r : NativeResult}
    (hr : Outcome R schedule t r) : Steps .spec host (body schedule [] (store schedule)) (resultFrame t r) := by
  cases hr with
  | values history => exact (history_reached ha hl history).trans (Relation.ReflTransGen.single (body_nil_step _ _))
  | @trap b remaining p s t history reply =>
    have hc := continuation_trap b s t p (calls remaining) (hl _ _ _ _ history)
      ((ha _ _ _ _ history _ _).mpr ⟨.trap, reply, rfl⟩)
    have hb : Steps .spec host (body (b :: remaining) p s) (trapped (coreValues p) (calls remaining) t) := by
      simpa [body, calls] using hc
    exact (history_reached ha hl history).trans (hb.trans (trapped_to_frame _ _ _))

theorem outcome_trace (ha : Adequate host R schedule) (hl : Lookup R schedule) {t : Store Bool} {r : NativeResult}
    (hr : Outcome R schedule t r) (hv : CallerStart.VoidResult r) :
    Steps .spec host (body schedule [] (store schedule)) (done t r) :=
  (outcome_frame ha hl hr).trans (Relation.ReflTransGen.single ((frame_step_iff t r _).mpr ⟨hv, rfl⟩))

theorem body_finishes_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) (d : Config Bool) (res : Result) :
    Entry.Finishes .spec host (body schedule [] (store schedule)) d res ↔
      ∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := by
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨a, rfl, hp⟩ := reachable ha hl hs
    obtain ⟨t, r, rfl, he⟩ := result_control hc
    exact ⟨t, r, hp.1, hp.2, rfl, he⟩
  · rintro ⟨t, r, hr, hv, rfl, rfl⟩
    exact ⟨outcome_trace ha hl hr hv, rfl⟩
end Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
