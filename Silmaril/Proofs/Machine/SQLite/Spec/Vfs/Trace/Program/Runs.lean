module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

variable {N : Type} {α β : Type}

/-! ## Dependent response matching -/

theorem respFor?_self [DecidableEq N] (o : Op N) (r : o.Resp) :
    (⟨o, r⟩ : Event N).respFor? o = some r := by
  cases o <;> simp [Event.respFor?]

theorem eq_of_respFor?_eq_some [DecidableEq N] {e : Event N} {o : Op N} {r : o.Resp}
    (h : e.respFor? o = some r) : e = ⟨o, r⟩ := by
  rcases e with ⟨o', r'⟩
  cases o' <;> cases o <;> simp only [Event.respFor?, reduceCtorEq] at h
  all_goals
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      cases h
      rfl
    · cases h

theorem respFor?_eq_some_iff [DecidableEq N] (e : Event N) (o : Op N) (r : o.Resp) :
    e.respFor? o = some r ↔ e = ⟨o, r⟩ :=
  ⟨eq_of_respFor?_eq_some, fun h => h ▸ respFor?_self o r⟩

/-! ## Replay interpreter -/

theorem resume_op [DecidableEq N] (o : Op N) (k : o.Resp → Free N α) (r : o.Resp) :
    (Free.op o k).resume ⟨o, r⟩ = some (k r) := by
  simp [Free.resume, respFor?_self]

theorem resume_eq_some [DecidableEq N] {p q : Free N α} {e : Event N}
    (h : p.resume e = some q) :
    ∃ (o : Op N) (k : o.Resp → Free N α) (r : o.Resp),
      p = .op o k ∧ e = ⟨o, r⟩ ∧ q = k r := by
  cases p with
  | pure a => simp [Free.resume] at h
  | op o k =>
    simp only [Free.resume, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact ⟨o, k, r, rfl, eq_of_respFor?_eq_some hr, rfl⟩

theorem replay_append [DecidableEq N] (p : Free N α) (t u : Trace N) :
    p.replay (t ++ u) = (p.replay t).bind fun q => q.replay u := by
  induction t generalizing p with
  | nil => rfl
  | cons e t ih =>
    simp only [List.cons_append, Free.replay]
    cases p.resume e <;> simp [ih]

theorem replay_of_runs [DecidableEq N] {p : Free N α} {t : Trace N} {a : α}
    (h : p.Runs t a) : p.replay t = some (.pure a) := by
  induction h with
  | pure a => rfl
  | op _ ih => simp [Free.replay, resume_op, ih]

theorem runs_of_replay [DecidableEq N] {p : Free N α} {t : Trace N} {a : α}
    (h : p.replay t = some (.pure a)) : p.Runs t a := by
  induction t generalizing p with
  | nil =>
    simp only [Free.replay, Option.some.injEq] at h
    subst h; exact .pure a
  | cons e t ih =>
    simp only [Free.replay, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, ht⟩ := h
    obtain ⟨o, k, r, rfl, rfl, rfl⟩ := resume_eq_some hq
    exact .op (ih ht)

theorem runs_iff_replay [DecidableEq N] (p : Free N α) (t : Trace N) (a : α) :
    p.Runs t a ↔ p.replay t = some (.pure a) :=
  ⟨replay_of_runs, runs_of_replay⟩

theorem result?_eq_some_iff (p : Free N α) (a : α) : p.result? = some a ↔ p = .pure a := by
  cases p <;> simp [Free.result?]

theorem runs_iff_complete? [DecidableEq N] (p : Free N α) (t : Trace N) (a : α) :
    p.Runs t a ↔ p.complete? t = some a := by
  rw [runs_iff_replay, Free.complete?]
  constructor
  · intro h; simp [h, Free.result?]
  · intro h
    simp only [Option.bind_eq_some_iff, result?_eq_some_iff] at h
    obtain ⟨q, hq, rfl⟩ := h
    exact hq

theorem replay_of_prefix [DecidableEq N] {p : Free N α} {t : Trace N}
    (h : p.Prefix t) : ∃ q, p.replay t = some q := by
  induction h with
  | nil p => exact ⟨p, rfl⟩
  | op _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q, by simp [Free.replay, resume_op, hq]⟩

theorem prefix_of_replay [DecidableEq N] {p q : Free N α} {t : Trace N}
    (h : p.replay t = some q) : p.Prefix t := by
  induction t generalizing p with
  | nil => exact .nil p
  | cons e t ih =>
    simp only [Free.replay, Option.bind_eq_some_iff] at h
    obtain ⟨q', hq', ht⟩ := h
    obtain ⟨o, k, r, rfl, rfl, rfl⟩ := resume_eq_some hq'
    exact .op (ih ht)

theorem prefix_iff_replay [DecidableEq N] (p : Free N α) (t : Trace N) :
    p.Prefix t ↔ (p.replay t).isSome := by
  rw [Option.isSome_iff_exists]
  exact ⟨replay_of_prefix, fun ⟨_, h⟩ => prefix_of_replay h⟩

/-! ## Structure of complete and prefix traces -/

theorem Runs.prefix {p : Free N α} {t : Trace N} {a : α} (h : p.Runs t a) : p.Prefix t := by
  induction h with
  | pure a => exact .nil _
  | op _ ih => exact .op ih

theorem Prefix.of_append {p : Free N α} {t u : Trace N} (h : p.Prefix (t ++ u)) :
    p.Prefix t := by
  induction t generalizing p with
  | nil => exact .nil p
  | cons e t ih =>
    cases h with
    | op h => exact .op (ih h)

theorem Runs.functional {p : Free N α} {t : Trace N} {a b : α}
    (ha : p.Runs t a) (hb : p.Runs t b) : a = b := by
  induction ha with
  | pure a => cases hb; rfl
  | op _ ih => cases hb with | op hb => exact ih hb

/-- A complete trace is maximal: no nonempty extension of it is observable. -/
theorem Runs.eq_nil_of_prefix_append {p : Free N α} {t u : Trace N} {a : α}
    (ha : p.Runs t a) (hu : p.Prefix (t ++ u)) : u = [] := by
  induction ha with
  | pure a => cases hu with | nil => rfl
  | op _ ih => cases hu with | op hu => exact ih hu

/-! ## Sequential composition: complete traces of `bind` are concatenations -/

theorem Runs.bind {p : Free N α} {f : α → Free N β} {t₁ t₂ : Trace N} {a : α} {b : β}
    (h₁ : p.Runs t₁ a) (h₂ : (f a).Runs t₂ b) : (p.bind f).Runs (t₁ ++ t₂) b := by
  induction h₁ with
  | pure a => exact h₂
  | op _ ih => exact .op (ih h₂)

theorem runs_bind_iff (p : Free N α) (f : α → Free N β) (t : Trace N) (b : β) :
    (p.bind f).Runs t b ↔
      ∃ t₁ t₂ a, t = t₁ ++ t₂ ∧ p.Runs t₁ a ∧ (f a).Runs t₂ b := by
  constructor
  · intro h
    induction p generalizing t with
    | pure a => exact ⟨[], t, a, rfl, .pure a, h⟩
    | op o k ih =>
      cases h with
      | op h =>
        obtain ⟨t₁, t₂, a, rfl, h₁, h₂⟩ := ih _ _ h
        exact ⟨_ :: t₁, t₂, a, rfl, .op h₁, h₂⟩
  · rintro ⟨t₁, t₂, a, rfl, h₁, h₂⟩
    exact Runs.bind h₁ h₂

theorem prefix_bind_iff (p : Free N α) (f : α → Free N β) (t : Trace N) :
    (p.bind f).Prefix t ↔
      p.Prefix t ∨ ∃ t₁ t₂ a, t = t₁ ++ t₂ ∧ p.Runs t₁ a ∧ (f a).Prefix t₂ := by
  constructor
  · intro h
    induction p generalizing t with
    | pure a => exact .inr ⟨[], t, a, rfl, .pure a, h⟩
    | op o k ih =>
      cases h with
      | nil => exact .inl (.nil _)
      | op h =>
        rcases ih _ _ h with h | ⟨t₁, t₂, a, rfl, h₁, h₂⟩
        · exact .inl (.op h)
        · exact .inr ⟨_ :: t₁, t₂, a, rfl, .op h₁, h₂⟩
  · rintro (h | ⟨t₁, t₂, a, rfl, h₁, h₂⟩)
    · induction h with
      | nil => exact .nil _
      | op _ ih => exact .op ih
    · induction h₁ with
      | pure a => exact h₂
      | op _ ih => exact .op (ih h₂)

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program
