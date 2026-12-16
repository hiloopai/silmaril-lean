module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Branching.Defs
import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Thms
import Silmaril.Wasm.Abstract.HostCall.Thms

/-! # Finite host replies and an infinite sequence of zero replies -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Branching.Proofs

open Core Validation Numerics

variable (P : Profile) {r : Result} {t : Store Unit}

private theorem nullary : Expand (signature .nil) (.func .nil (.cons .i32 .nil)) :=
  Expand.iff.mpr rfl

theorem step_iff : Invoked P host 0 store t r ↔ t = store ∧ (r = status 0 ∨ r = .trap) := by
  have hf : store.funcs[0]? = some step := rfl
  constructor
  · intro done
    rcases Abstract.coreHost_call_run (ws := []) (us := []) (hh := ()) hf rfl nullary rfl
      done.1 (fun _ => Step.result_stuck r) with ⟨_, no⟩ | ⟨v, q, ans, rest⟩
    · exact (no (.answer (store, .trap)) ⟨rfl, .inr rfl⟩).elim
    rcases rest.cases_head with eq | ⟨_, bad, _⟩
    · have ht : v = t := congrArg Config.store eq
      refine ⟨ht.symm.trans ans.1, ?_⟩
      have hr := congrArg (fun c : Config Unit => SingleThreaded.Det.fnv c.code) eq
      rcases ans.2 with rfl | rfl <;> cases r <;>
        simp [status, Result.toAdmin, SingleThreaded.Det.fnv, Admin.val?] at hr ⊢
      exact hr.symm
    · exact (Step.result_stuck q bad).elim
  · intro ans
    exact ⟨(Abstract.coreHost_answer_step (host := host) (us := []) (h := ()) hf nullary
      rfl rfl ans).steps, rfl⟩

theorem step_ok : StepOK P host inst ⟨0⟩ 0 (· = store) where
  index := rfl
  bound := by rintro _ rfl; exact ⟨step, rfl, nullary⟩
  result := by
    rintro _ _ _ rfl h
    rcases (step_iff P).mp h with ⟨rfl, rfl | rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl .trap

private theorem zero : Invoked P host 0 store store (status 0) := (step_iff P).mpr ⟨rfl, .inl rfl⟩
private theorem trap : Invoked P host 0 store store .trap := (step_iff P).mpr ⟨rfl, .inr rfl⟩

private theorem zeros (n : Nat) :
    Executes (Invoked P host 0) (some n) n store store (status 0) := by
  induction n with
  | zero => exact .pause
  | succ n ih => exact .more (zero P) ih

private theorem outcomes {b k s} (path : Executes (Invoked P host 0) b k s t r) (hs : s = store) :
    t = store ∧ (r = status 0 ∨ r = .trap ∧ 0 < k) := by
  induction path with
  | pause => exact ⟨hs, .inl rfl⟩
  | stop h hr =>
    rcases (step_iff P).mp (hs ▸ h) with ⟨ht, h0 | ht'⟩
    · exact (hr.ne_zero h0).elim
    · exact ⟨ht, .inr ⟨ht', Nat.zero_lt_succ 0⟩⟩
  | more h _ ih =>
    obtain ⟨ht, hr⟩ := ih ((step_iff P).mp (hs ▸ h)).1
    exact ⟨ht, hr.imp_right fun h => ⟨h.1, Nat.zero_lt_succ _⟩⟩

theorem run_iff (fuel : BitVec 32) :
    Entry.Finishes P host (invoke store 1 [.i32 fuel]) ⟨t, {}, r.toAdmin⟩ r ↔
      t = store ∧ (r = status 0 ∨ r = .trap ∧ fuel ≠ 0) := by
  rw [run_invoke_iff (fi := run) (ty := ⟨1⟩) (step_ok P) rfl rfl rfl (Expand.iff.mpr rfl)]
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨ht, hr⟩ := outcomes P h rfl
    refine ⟨ht, hr.imp_right fun ⟨ht', pos⟩ => ⟨ht', ?_⟩⟩
    rintro rfl
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le pos h.bounded.1)
  · rintro ⟨rfl, rfl | ⟨rfl, hn⟩⟩
    · exact ⟨_, zeros P _⟩
    rw [fuel_pred hn]
    exact ⟨1, .stop (fuel := some (fuel - 1).toNat) (trap P) .trap⟩

theorem drive_iff :
    Entry.Finishes P host (invoke store 2 []) ⟨t, {}, r.toAdmin⟩ r ↔
      t = store ∧ r = .trap := by
  rw [drive_invoke_iff (fi := drive) (ty := ⟨0⟩) (step_ok P) rfl rfl rfl nullary]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨ht, hr⟩ := outcomes P h rfl
    exact ⟨ht, (hr.resolve_left h.stops.ne_zero).1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, .stop (fuel := none) (trap P) .trap⟩

theorem drive_diverges : Diverges P host (invoke store 2 []) := by
  rw [drive_invoke_diverges_iff (fi := drive) (ty := ⟨0⟩) (step_ok P) rfl rfl rfl nullary]
  exact .inr ⟨fun _ => store, rfl, fun _ => zero P⟩

end Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Branching.Proofs
