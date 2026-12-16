module

public import Silmaril.SSA.SSAClosurePaths.Defs

/-! Decompose a finite activation into successful local operations. -/

public section

namespace SSA.Closure.Paths.Plan

variable {M : Schema} {I : Runtime M} {A B : Type} {w : Word I} {a b : A}

theorem done_iff : (done a : Plan I A).Exec w b ↔ w = [] ∧ b = a := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .done _

theorem tick_iff {p : Plan I A} :
    p.tick.Exec w a ↔ ∃ u, w = none :: u ∧ p.Exec u a := by
  constructor
  · intro h; cases h with | tick h => exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, h⟩; exact .tick h

theorem ask_iff {q : Query I} {k : Reply I q → Plan I A} :
    (ask q k).Exec w a ↔ ∃ y u, w = some ⟨q, y⟩ :: u ∧ (k y).Exec u a := by
  constructor
  · intro h; cases h with | ask y h => exact ⟨y, _, rfl, h⟩
  · rintro ⟨y, _, rfl, h⟩; exact .ask y h

theorem Exec.bind {p : Plan I A} {f : A → Plan I B} {u v : Word I} {b : B}
    (h : p.Exec u a) (j : (f a).Exec v b) : (p.bind f).Exec (u ++ v) b := by
  induction h with
  | done => exact j
  | tick _ ih => exact .tick (ih j)
  | ask y _ ih => exact .ask y (ih j)

theorem bind_iff {p : Plan I A} {f : A → Plan I B} {z : B} :
    (p.bind f).Exec w z ↔ ∃ a u v, p.Exec u a ∧ (f a).Exec v z ∧ w = u ++ v := by
  constructor
  · induction p generalizing w with
    | done a => exact fun h => ⟨_, [], w, .done a, h, rfl⟩
    | tick p ih =>
      intro h
      obtain ⟨_, rfl, h'⟩ := tick_iff.mp h
      obtain ⟨a, u, v, l, r, rfl⟩ := ih h'
      exact ⟨a, _, v, .tick l, r, rfl⟩
    | ask q k ih =>
      intro h
      obtain ⟨y, _, rfl, h'⟩ := ask_iff.mp h
      obtain ⟨a, u, v, l, r, rfl⟩ := ih y h'
      exact ⟨a, _, v, .ask y l, r, rfl⟩
  · rintro ⟨a, u, v, l, r, rfl⟩
    exact l.bind r

end SSA.Closure.Paths.Plan
