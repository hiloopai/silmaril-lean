module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

variable {N σ : Type} {α : Type} {m : Type → Type}

/-! ## Effect logging erases to `Free.fold` -/

theorem fst_foldTrace [Monad m] [LawfulMonad m] (h : (o : Op N) → m o.Resp) (p : Free N α) :
    Prod.fst <$> p.foldTrace h = p.fold h := by
  induction p with
  | pure a => simp [Free.foldTrace, Free.fold]
  | op o k ih => simp [Free.foldTrace, Free.fold, ← ih]

theorem run_logHandler [Monad m] (h : (o : Op N) → m o.Resp) (o : Op N) (log : Trace N) :
    (logHandler h o).run log = h o >>= fun r => Pure.pure (r, log ++ [⟨o, r⟩]) := rfl

theorem run_fold_logHandler [Monad m] [LawfulMonad m] (h : (o : Op N) → m o.Resp)
    (p : Free N α) (log : Trace N) :
    (p.fold (logHandler h)).run log =
      (fun x => (x.1, log ++ x.2)) <$> p.foldTrace h := by
  induction p generalizing log with
  | pure a => simp [Free.foldTrace, Free.fold]
  | op o k ih =>
    simp [Free.foldTrace, Free.fold, run_logHandler, ih]

theorem run'_fold_logHandler [Monad m] [LawfulMonad m] (h : (o : Op N) → m o.Resp)
    (p : Free N α) (log : Trace N) :
    (p.fold (logHandler h)).run' log = p.fold h := by
  change Prod.fst <$> (p.fold (logHandler h)).run log = _
  rw [run_fold_logHandler, ← fst_foldTrace h p]
  simp [Functor.map_map]

/-! ## Deterministic state handlers: logged runs are exactly replays -/

theorem run_foldTrace_toStateM_op (step : StepHandler N σ) (o : Op N)
    (k : o.Resp → Free N α) (s : σ) :
    ((Free.op o k).foldTrace step.toStateM).run s =
      (let x := ((k (step s o).1).foldTrace step.toStateM).run (step s o).2
       ((x.1.1, ⟨o, (step s o).1⟩ :: x.1.2), x.2)) := rfl

theorem run_foldTrace_toStateM_iff (step : StepHandler N σ) (p : Free N α)
    (s : σ) (a : α) (t : Trace N) (s' : σ) :
    (p.foldTrace step.toStateM).run s = ((a, t), s') ↔
      p.Runs t a ∧ Trace.Replays step s t s' := by
  constructor
  · intro h
    induction p generalizing s t with
    | pure b =>
      have h' : ((b, []), s) = ((a, t), s') := h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
      exact ⟨.pure b, .nil s⟩
    | op o k ih =>
      rw [run_foldTrace_toStateM_op] at h
      generalize hx : ((k (step s o).1).foldTrace step.toStateM).run (step s o).2 = x at h
      simp only at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨hr, hp⟩ := ih _ _ _ hx
      exact ⟨.op hr, .cons rfl hp⟩
  · rintro ⟨hr, hp⟩
    induction hr generalizing s with
    | pure b => cases hp; rfl
    | op _ ih =>
      cases hp with
      | cons hr hp =>
        subst hr
        rw [run_foldTrace_toStateM_op, ih _ hp]

theorem run_fold_toStateM_iff (step : StepHandler N σ) (p : Free N α)
    (s : σ) (a : α) (s' : σ) :
    (p.fold step.toStateM).run s = (a, s') ↔
      ∃ t, p.Runs t a ∧ Trace.Replays step s t s' := by
  have e : (p.fold step.toStateM).run s =
      (fun x => (x.1.1, x.2)) ((p.foldTrace step.toStateM).run s) := by
    rw [← fst_foldTrace]; rfl
  rw [e]
  constructor
  · intro h
    generalize hx : (p.foldTrace step.toStateM).run s = x at h
    obtain ⟨⟨a', t⟩, s''⟩ := x
    simp only at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨t, (run_foldTrace_toStateM_iff step p s _ t _).mp hx⟩
  · rintro ⟨t, h⟩
    rw [(run_foldTrace_toStateM_iff step p s a t s').mpr h]

/-! ## Replay relation -/

theorem Replays.functional {step : StepHandler N σ} {s s₁ s₂ : σ} {t : Trace N}
    (h₁ : Trace.Replays step s t s₁) (h₂ : Trace.Replays step s t s₂) : s₁ = s₂ := by
  induction h₁ with
  | nil => cases h₂; rfl
  | cons _ _ ih => cases h₂ with | cons _ h₂ => exact ih h₂

theorem replays_append_iff (step : StepHandler N σ) (s s'' : σ) (t u : Trace N) :
    Trace.Replays step s (t ++ u) s'' ↔
      ∃ s', Trace.Replays step s t s' ∧ Trace.Replays step s' u s'' := by
  constructor
  · intro h
    induction t generalizing s with
    | nil => exact ⟨s, .nil s, h⟩
    | cons e t ih =>
      cases h with
      | cons hr h =>
        obtain ⟨s', h₁, h₂⟩ := ih _ h
        exact ⟨s', .cons hr h₁, h₂⟩
  · rintro ⟨s', h₁, h₂⟩
    induction h₁ with
    | nil => exact h₂
    | cons hr _ ih => exact .cons hr (ih h₂)

/-- From a fixed state, a deterministic handler admits at most one trace for each
operation sequence: the responses are forced. -/
theorem Replays.eq_of_ops {step : StepHandler N σ} {s s₁ s₂ : σ} {t u : Trace N}
    (h₁ : Trace.Replays step s t s₁) (h₂ : Trace.Replays step s u s₂)
    (hops : t.map Event.op = u.map Event.op) : t = u := by
  induction h₁ generalizing u with
  | nil => cases u with
    | nil => rfl
    | cons _ _ => simp at hops
  | cons hr _ ih =>
    cases h₂ with
    | nil => simp at hops
    | cons hr' h₂ =>
      simp only [List.map_cons, List.cons.injEq] at hops
      obtain ⟨rfl, hops⟩ := hops
      subst hr hr'
      rw [ih h₂ hops]

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program
