module
public import Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite.Local
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Proofs
open Silmaril.Wasm.Execution.Core
open ImportFamily
variable {k : Nat} {host : HostSemantics (Fin k)} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}

theorem next (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {a : Control k} {d : Config (Fin k)}
    (hp : Admitted R hk schedule a) (hs : Step .spec host (config hk schedule a) d) :
    ∃ b, d = config hk schedule b ∧ Admitted R hk schedule b := by
  cases a with
  | entry => exact ⟨.invocation, start_inv hs, trivial⟩
  | invocation => exact ⟨.body schedule [] (store hk schedule), invoke_inv hs, .initial⟩
  | body remaining p s =>
    cases remaining with
    | nil => exact ⟨.frame s (.values p), body_nil_inv p s hs, .values hp⟩
    | cons i rest => exact ⟨.parked i rest p s, body_call_inv i rest p s (hl _ _ _ _ hp) hs, hp⟩
  | parked i remaining p s =>
    rcases (parked_step_iff ha hl i remaining p s hp d).mp hs with ⟨q, t, hq, he⟩ | ⟨t, ht, he⟩ | ⟨_, he⟩
    · exact ⟨.body remaining (p ++ q) t, he, .values hp hq⟩
    · exact ⟨.trapped (CallSchedule.coreValues p) (calls hk remaining) t, he, .trap hp ht⟩
    · exact ⟨.parked i remaining p s, he, hp⟩
  | trapped w tail s =>
    rcases trapped_descent w tail s hs with ⟨u, rest, _, he⟩ | he
    · exact ⟨.trapped u rest s, he, hp⟩
    · exact ⟨.frame s .trap, he, hp⟩
  | frame s r =>
    obtain ⟨hv, he⟩ := (frame_step_iff s r _).mp hs
    exact ⟨.done s r, he, hp, hv⟩
  | done s r => exact False.elim (Step.result_stuck r.toCore hs)

theorem reachable (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {d : Config (Fin k)}
    (hs : Steps .spec host (entry hk schedule) d) : ∃ a, d = config hk schedule a ∧ Admitted R hk schedule a := by
  induction hs with
  | refl => exact ⟨.entry, rfl, trivial⟩
  | tail _ hs ih =>
    obtain ⟨a, rfl, hp⟩ := ih
    exact next ha hl hp hs

theorem step_not_result {c d : Config (Fin k)} (hs : Step .spec host c d) (res : Result) : c.code ≠ res.toAdmin := by
  intro he
  obtain ⟨s, f, code⟩ := c
  change code = res.toAdmin at he
  subst code
  exact Step.result_stuck res hs

theorem result_control {a : Control k} {res : Result} (hc : (config hk schedule a).code = res.toAdmin) :
    ∃ t r, a = .done t r ∧ res = r.toCore := by
  cases a with
  | entry => exact False.elim (step_not_result (start_step hk schedule (absentHost k)) res hc)
  | invocation => exact False.elim (step_not_result (invoke_step hk schedule (absentHost k)) res hc)
  | done t r => exact ⟨t, r, rfl, (HostTransport.result_admin_inj hc).symm⟩
  | body remaining p s | parked i remaining p s | trapped w tail s | frame t r =>
    have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
    cases res <;> simp [config, body, parked, trapped, resultFrame, wrap, Result.toAdmin,
      Silmaril.Wasm.SingleThreaded.Det.fnv_vals, Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

/-- Exact final configuration, result and actual Core store; no termination premise. -/
theorem finishes_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (d : Config (Fin k)) (res : Result) :
    Entry.Finishes .spec host (entry hk schedule) d res ↔
      ∃ t r, Outcome R schedule (store hk schedule) t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := by
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨a, rfl, hp⟩ := reachable ha hl hs
    obtain ⟨t, r, rfl, he⟩ := result_control hc
    exact ⟨t, r, hp.1, hp.2, rfl, he⟩
  · rintro ⟨t, r, hr, hv, rfl, rfl⟩
    exact finishes_of_outcome ha hl hr hv

theorem admitted_reachable (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {c d : Config (Fin k)} (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (hs : Steps .spec host c d) :
    ∃ a, d = config hk schedule a ∧ Admitted R hk schedule a := by
  rw [instantiate_inv hk schedule hi] at hs
  exact reachable ha hl hs

theorem admitted_finishes_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {c : Config (Fin k)} (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (d : Config (Fin k)) (res : Result) :
    Entry.Finishes .spec host c d res ↔
      ∃ t r, Outcome R schedule (store hk schedule) t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := by
  rw [instantiate_inv hk schedule hi]
  exact finishes_iff ha hl d res

theorem result_store_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {c : Config (Fin k)} (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (t : Store (Fin k)) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ d.store = t) ↔
      ∃ r, Outcome R schedule (store hk schedule) t r ∧ CallerStart.VoidResult r ∧ res = r.toCore := by
  constructor
  · rintro ⟨d, hd, he⟩
    obtain ⟨u, r, hr, hv, rfl, hx⟩ := (admitted_finishes_iff ha hl hi d res).mp hd
    change u = t at he
    subst u
    exact ⟨r, hr, hv, hx⟩
  · rintro ⟨r, hr, hv, rfl⟩
    exact ⟨done t r, (admitted_finishes_iff ha hl hi _ _).mpr ⟨t, r, hr, hv, rfl, rfl⟩, rfl⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Proofs
