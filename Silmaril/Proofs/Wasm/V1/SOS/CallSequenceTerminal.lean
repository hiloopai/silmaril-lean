module
public import Silmaril.Wasm.V1.SOS.CallSequence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallSequence
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceContinuation
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceExit
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceEntry
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceAdmission
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSequence.Proofs
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit} {R : Replies} {n : Nat}

theorem parked_terminal_iff (ha : Adequate host R n) (hl : Lookup R n)
    {k : Nat} {p : Values} {s : Store Unit} (hp : History R n (k + 1) p s) :
    Terminal host (parked k p s) ↔ (∀ q t, ¬ R s q t) ∧ ¬ host () s [] .diverged := by
  constructor
  · intro hn
    constructor
    · intro q t hq
      exact hn _ (SequentialRaw.host_continuation_return s t (coreValues p) (calls k) q.toCore
        (hl _ _ _ hp) ((ha _ _ _ hp _ _).mpr ⟨q, hq, rfl⟩))
    · intro hd
      exact hn _ (SequentialRaw.host_continuation_div s (coreValues p) (calls k) (hl _ _ _ hp) hd)
  · rintro ⟨hR, hD⟩ d hs
    rcases (parked_step_iff ha hl k p s hp d).mp hs with ⟨q, t, hq, _⟩ | ⟨t, ht, _⟩ | ⟨hd, _⟩
    · exact hR (.values q) t hq
    · exact hR .trap t ht
    · exact hD hd

theorem frame_terminal_iff (t : Store Unit) (r : NativeResult) :
    Terminal host (resultFrame t r) ↔ ¬ CallerStart.VoidResult r := by
  constructor
  · intro hn hv
    exact hn _ ((CallerPolicy.frame_step_iff t r _).mpr ⟨hv, rfl⟩)
  · intro hn d hs
    exact hn ((CallerPolicy.frame_step_iff t r d).mp hs).1

theorem terminal_steps_eq {c d : Config Unit} (hn : Terminal host c) (hs : Steps .spec host c d) : c = d := by
  rcases hs.cases_head with he | ⟨e, he, _⟩
  · exact he
  · exact False.elim (hn e he)

theorem trapped_not_terminal (w : List Val) (tail : List Admin) (t : Store Unit) :
    ¬ Terminal host (trapped w tail t) := by
  intro hn
  have he := congrArg Config.code (terminal_steps_eq hn (trapped_to_frame w tail t))
  simp [trapped, wrap, SequentialRaw.wrap, SequentialStart.wrap, resultFrame,
    CallerPolicy.config, Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin] at he

theorem terminal_control (ha : Adequate host R n) (hl : Lookup R n) {a : Control}
    (hp : Admitted R n a) (hn : Terminal host (config a)) :
    HostBlocked host R n (config a) ∨ ArityBlocked R n (config a) ∨ Finished R n (config a) := by
  cases a with
  | body k p s =>
    cases k with
    | zero => exact False.elim (hn _ (body_zero_step p s))
    | succ k =>
      have hc := call_continuation_step (host := host) s (coreValues p) (calls k) (hl _ _ _ hp)
      exact False.elim (hn _ hc)
  | parked k p s =>
    obtain ⟨hR, hD⟩ := (parked_terminal_iff ha hl hp).mp hn
    exact .inl ⟨k, p, s, hp, rfl, hR, hD⟩
  | trapped w tail t => exact False.elim (trapped_not_terminal w tail t hn)
  | frame t r =>
    have hv := (frame_terminal_iff t r).mp hn
    cases r with
    | trap => exact False.elim (hv trivial)
    | values p =>
      cases hp with
      | values history => exact .inr (.inl ⟨p, t, history, hv, rfl⟩)
  | done t r => exact .inr (.inr ⟨t, r, hp.1, hp.2, rfl⟩)

theorem terminal_cases (ha : Adequate host R n) (hl : Lookup R n) (d : Config Unit) :
    (Steps .spec host (body n [] (store n)) d ∧ Terminal host d) ↔
      HostBlocked host R n d ∨ ArityBlocked R n d ∨ Finished R n d := by
  constructor
  · rintro ⟨hs, hn⟩
    obtain ⟨a, rfl, hp⟩ := reachable ha hl hs
    exact terminal_control ha hl hp hn
  · rintro (⟨k, p, s, hp, rfl, hR, hD⟩ | ⟨p, t, hp, hne, rfl⟩ | ⟨t, r, hr, hv, rfl⟩)
    · have hc : Step .spec host (body (k + 1) p s) (parked k p s) :=
        call_continuation_step s (coreValues p) (calls k) (hl _ _ _ hp)
      exact ⟨(history_reached ha hl hp).trans (Relation.ReflTransGen.single hc),
        (parked_terminal_iff ha hl hp).mpr ⟨hR, hD⟩⟩
    · exact ⟨outcome_frame ha hl (.values hp), (frame_terminal_iff t (.values p)).mpr hne⟩
    · exact ⟨outcome_trace ha hl hr hv, fun _ hs => Step.result_stuck r.toCore hs⟩

theorem entry_terminal_cases (ha : Adequate host R n) (hl : Lookup R n) (d : Config Unit) :
    (Steps .spec host (entry n) d ∧ Terminal host d) ↔
      HostBlocked host R n d ∨ ArityBlocked R n d ∨ Finished R n d := by
  constructor
  · rintro ⟨hs, hn⟩
    rcases (entry_steps_iff n d).mp hs with rfl | rfl | hs
    · exact False.elim (hn _ (start_step n host))
    · exact False.elim (hn _ (invoke_step n host))
    · exact (terminal_cases ha hl d).mp ⟨hs, hn⟩
  · intro h
    obtain ⟨hs, hn⟩ := (terminal_cases ha hl d).mpr h
    exact ⟨(entry_prefix n host).trans hs, hn⟩

theorem blocked_iff (ha : Adequate host R n) (hl : Lookup R n) (d : Config Unit) :
    (Steps .spec host (entry n) d ∧ Terminal host d ∧ ∀ res : Result, d.code ≠ res.toAdmin) ↔
      HostBlocked host R n d ∨ ArityBlocked R n d := by
  constructor
  · rintro ⟨hs, hn, hres⟩
    rcases (entry_terminal_cases ha hl d).mp ⟨hs, hn⟩ with hh | hf | ⟨t, r, _, _, rfl⟩
    · exact .inl hh
    · exact .inr hf
    · exact False.elim (hres r.toCore rfl)
  · intro h
    have ht := (entry_terminal_cases ha hl d).mpr (h.elim Or.inl (Or.inr ∘ Or.inl))
    refine ⟨ht.1, ht.2, ?_⟩
    rcases h with ⟨k, p, s, _, rfl, _, _⟩ | ⟨p, t, _, _, rfl⟩
    · intro res hc
      obtain ⟨_, _, he, _⟩ := result_control (a := .parked k p s) hc
      cases he
    · intro res hc
      obtain ⟨_, _, he, _⟩ := result_control (a := .frame t (.values p)) hc
      cases he
theorem instantiated_terminal_cases (ha : Adequate host R n) (hl : Lookup R n) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) (d : Config Unit) :
    (Steps .spec host c d ∧ Terminal host d) ↔
      HostBlocked host R n d ∨ ArityBlocked R n d ∨ Finished R n d := by
  rw [instantiate_inv n hc]
  exact entry_terminal_cases ha hl d

theorem instantiated_blocked_iff (ha : Adequate host R n) (hl : Lookup R n) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) (d : Config Unit) :
    (Steps .spec host c d ∧ Terminal host d ∧ ∀ res : Result, d.code ≠ res.toAdmin) ↔
      HostBlocked host R n d ∨ ArityBlocked R n d := by
  rw [instantiate_inv n hc]
  exact blocked_iff ha hl d

end Silmaril.Wasm.V1.SOS.CallSequence.Proofs
