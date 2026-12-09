module
public import Silmaril.Wasm.V1.SOS.CallSequence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceContinuation
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceExit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSequence.Proofs
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit} {R : Replies} {n : Nat}

theorem body_zero (p : Values) (s : Store Unit) : body 0 p s = CallerPolicy.config (.label s (.values p)) := by
  simp [body, calls, CallerPolicy.config]
  rfl

theorem body_zero_step (p : Values) (s : Store Unit) : Step .spec host (body 0 p s) (resultFrame s (.values p)) := by
  rw [body_zero]
  exact .ctxtFrame .labelVals

theorem next (ha : Adequate host R n) (hl : Lookup R n) {a : Control} {d : Config Unit}
    (hp : Admitted R n a) (hs : Step .spec host (config a) d) :
    ∃ b, d = config b ∧ Admitted R n b := by
  cases a with
  | body k p s =>
    cases k with
    | zero =>
      have hh : Step .spec host (CallerPolicy.config (.label s (.values p))) d := by
        simpa only [config, body_zero] using hs
      exact ⟨.frame s (.values p), CallerPolicy.label_successor hh, .values hp⟩
    | succ k => exact ⟨.parked k p s, body_call_inv k p s (hl _ _ _ hp) hs, hp⟩
  | parked k p s =>
    rcases (parked_step_iff ha hl k p s hp d).mp hs with ⟨q, t, hq, he⟩ | ⟨t, ht, he⟩ | ⟨_, he⟩
    · exact ⟨.body k (p ++ q) t, he, .values hp hq⟩
    · exact ⟨.trapped (coreValues p) (calls k) t, he, .trap hp ht⟩
    · exact ⟨.parked k p s, he, hp⟩
  | trapped w tail t =>
    rcases trapped_inv w tail t hs with ⟨u, rest, he⟩ | ⟨_, _, he⟩
    · exact ⟨.trapped u rest t, he, hp⟩
    · exact ⟨.frame t .trap, he, hp⟩
  | frame t r =>
    obtain ⟨hv, he⟩ := (CallerPolicy.frame_step_iff t r _).mp hs
    exact ⟨.done t r, he, hp, hv⟩
  | done t r => exact False.elim (Step.result_stuck r.toCore hs)

theorem reachable (ha : Adequate host R n) (hl : Lookup R n) {d : Config Unit}
    (hs : Steps .spec host (body n [] (store n)) d) : ∃ a, d = config a ∧ Admitted R n a := by
  induction hs with
  | refl => exact ⟨.body n [] (store n), rfl, .initial⟩
  | tail _ hs ih =>
    obtain ⟨a, rfl, hp⟩ := ih
    exact next ha hl hp hs

theorem result_control {a : Control} {res : Result} (hc : (config a).code = res.toAdmin) :
    ∃ t r, a = .done t r ∧ res = r.toCore := by
  cases a with
  | done t r => exact ⟨t, r, rfl, (HostTransport.result_admin_inj hc).symm⟩
  | body k p s | parked k p s | trapped w tail t | frame t r =>
    have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
    cases res <;> simp [config, body, parked, trapped, resultFrame, wrap, SequentialRaw.wrap,
      SequentialStart.wrap, CallerPolicy.config, Result.toAdmin,
      Silmaril.Wasm.SingleThreaded.Det.fnv_vals, Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

theorem outcome_frame (ha : Adequate host R n) (hl : Lookup R n) {t : Store Unit} {r : NativeResult}
    (hr : Outcome R n t r) : Steps .spec host (body n [] (store n)) (resultFrame t r) := by
  cases hr with
  | values history => exact (history_reached ha hl history).trans (Relation.ReflTransGen.single (body_zero_step _ _))
  | @trap k p s t history reply =>
    have hc := continuation_trap s t p (calls k) (hl _ _ _ history)
      ((ha _ _ _ history _ _).mpr ⟨.trap, reply, rfl⟩)
    have hb : Steps .spec host (body (k + 1) p s) (trapped (coreValues p) (calls k) t) := by
      simpa [body, calls, List.replicate_succ] using hc
    exact (history_reached ha hl history).trans (hb.trans (trapped_to_frame _ _ _))

theorem outcome_trace (ha : Adequate host R n) (hl : Lookup R n) {t : Store Unit} {r : NativeResult}
    (hr : Outcome R n t r) (hv : CallerStart.VoidResult r) :
    Steps .spec host (body n [] (store n)) (done t r) :=
  (outcome_frame ha hl hr).trans (Relation.ReflTransGen.single ((CallerPolicy.frame_step_iff t r _).mpr ⟨hv, rfl⟩))

theorem body_finishes_iff (ha : Adequate host R n) (hl : Lookup R n) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host (body n [] (store n)) d res ↔
      ∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := by
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨a, rfl, hp⟩ := reachable ha hl hs
    obtain ⟨t, r, rfl, he⟩ := result_control hc
    exact ⟨t, r, hp.1, hp.2, rfl, he⟩
  · rintro ⟨t, r, hr, hv, rfl, rfl⟩
    exact ⟨outcome_trace ha hl hr hv, rfl⟩
end Silmaril.Wasm.V1.SOS.CallSequence.Proofs
