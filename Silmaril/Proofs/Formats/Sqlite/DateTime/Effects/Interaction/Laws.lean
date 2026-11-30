module

public import Silmaril.Formats.Sqlite.DateTime.Effects.Interaction.Defs

public section

namespace Silmaril.Proofs.Formats.Sqlite.DateTime.Effects.Interaction

open Silmaril.Formats.Sqlite.DateTime.Effects
open Silmaril.Formats.Sqlite.DateTime.Effects.Interaction

variable {α β σ : Type} {allows wider : Allows σ}

theorem run_iff (handler : Handler σ) {program : Interaction α} {before after : σ}
    {trace : List Event} {result : α} :
    run handler program before = some (trace, result, after) ↔
      Runs handler.graph program before trace result after := by
  constructor
  · induction program generalizing before trace result after with
    | done value =>
      intro h
      simp [run] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .done _ _
    | ask request resume ih =>
      intro h
      cases step : handler before request with
      | none => simp [run, step] at h
      | some pair =>
        obtain ⟨reply, next⟩ := pair
        cases rest : run handler (resume reply) next with
        | none => simp [run, step, rest] at h
        | some triple =>
          obtain ⟨tail, value, final⟩ := triple
          simp [run, step, rest] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .ask step (ih reply rest)
  · intro h
    induction h with
    | done => rfl
    | ask step _ ih =>
      unfold Handler.graph at step
      simp [run, step, ih]

theorem refine (sub : ∀ state request reply next,
    allows state request reply next → wider state request reply next)
    {program : Interaction α} {before after : σ} {trace : List Event} {result : α}
    (h : Runs allows program before trace result after) :
    Runs wider program before trace result after := by
  induction h with
  | done => exact .done _ _
  | ask step _ ih => exact .ask (sub _ _ _ _ step) ih

theorem total (h : allows.Total) (program : Interaction α) (state : σ) :
    ∃ trace result final, Runs allows program state trace result final := by
  induction program generalizing state with
  | done result => exact ⟨[], result, state, .done _ _⟩
  | ask request resume ih =>
    obtain ⟨reply, next, step⟩ := h state request
    obtain ⟨trace, result, final, rest⟩ := ih reply next
    exact ⟨_, _, _, .ask step rest⟩

theorem functional (h : allows.Functional)
    {program : Interaction α} {before afterLeft afterRight : σ}
    {left right : List Event} {resultLeft resultRight : α}
    (l : Runs allows program before left resultLeft afterLeft)
    (r : Runs allows program before right resultRight afterRight) :
    left = right ∧ resultLeft = resultRight ∧ afterLeft = afterRight := by
  induction l generalizing right resultRight afterRight with
  | done =>
    cases r
    exact ⟨rfl, rfl, rfl⟩
  | ask step _ ih =>
    cases r with
    | ask step' rest' =>
      obtain ⟨rfl, rfl⟩ := h _ _ _ _ _ _ step step'
      obtain ⟨rfl, rfl, rfl⟩ := ih rest'
      exact ⟨rfl, rfl, rfl⟩

theorem bind_runs {program : Interaction α} {next : α → Interaction β}
    {before mid after : σ} {left right : List Event} {value : α} {result : β}
    (h : Runs allows program before left value mid)
    (k : Runs allows (next value) mid right result after) :
    Runs allows (program.bind next) before (left ++ right) result after := by
  induction h with
  | done => exact k
  | ask step _ ih => exact .ask step (ih k)

theorem runs_bind {program : Interaction α} {next : α → Interaction β}
    {before after : σ} {trace : List Event} {result : β}
    (h : Runs allows (program.bind next) before trace result after) :
    ∃ left right value mid, trace = left ++ right ∧
      Runs allows program before left value mid ∧ Runs allows (next value) mid right result after := by
  induction program generalizing before trace result after with
  | done value => exact ⟨[], trace, value, before, rfl, .done _ _, h⟩
  | ask request resume ih =>
    cases h with
    | ask step rest =>
      obtain ⟨left, right, value, mid, rfl, prefixRun, suffixRun⟩ := ih _ rest
      exact ⟨_ :: left, right, value, mid, rfl, .ask step prefixRun, suffixRun⟩

theorem no_first_reply {request : Request} {resume : request.Reply → Interaction α}
    {before after : σ} {trace : List Event} {result : α}
    (missing : ∀ reply next, ¬allows before request reply next) :
    ¬ Runs allows (.ask request resume) before trace result after := by
  intro h
  cases h with
  | ask step _ => exact missing _ _ step

theorem bounded_mono {weight : Request → Nat} {program : Interaction α} {small large : Nat}
    (h : Bounded weight small program) (le : small ≤ large) : Bounded weight large program := by
  induction program generalizing small large with
  | done => trivial
  | ask request resume ih =>
    exact ⟨Nat.le_trans h.1 le, fun reply => ih reply (h.2 reply) (Nat.sub_le_sub_right le _)⟩

theorem bounded_bind {weight : Request → Nat} {program : Interaction α}
    {next : α → Interaction β} {left right : Nat}
    (h : Bounded weight left program) (k : ∀ x, Bounded weight right (next x)) :
    Bounded weight (left + right) (program.bind next) := by
  induction program generalizing left with
  | done result => exact bounded_mono (k result) (Nat.le_add_left right left)
  | ask request resume ih =>
    have le : weight request ≤ left := h.1
    refine ⟨Nat.le_trans le (Nat.le_add_right left right), fun reply => ?_⟩
    have budget : left + right - weight request = left - weight request + right := by omega
    rw [budget]
    exact ih reply (h.2 reply)

theorem trace_weight {weight : Request → Nat} {program : Interaction α} {bound : Nat}
    {before after : σ} {trace : List Event} {result : α}
    (h : Runs allows program before trace result after) (b : Bounded weight bound program) :
    (trace.map fun event => weight event.request).sum ≤ bound := by
  induction h generalizing bound with
  | done => simp
  | ask step _ ih =>
    have le := b.1
    have tail := ih (b.2 _)
    simp only [List.map_cons, List.sum_cons]
    omega

end Silmaril.Proofs.Formats.Sqlite.DateTime.Effects.Interaction
