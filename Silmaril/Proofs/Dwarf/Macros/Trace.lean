module

public import Silmaril.Dwarf.Macros.Defs

public section
namespace Silmaril.Proofs.Dwarf.Macros
open Silmaril.Dwarf.Macros

private theorem split_ops (units : List MacroUnit) (as bs : List Op) (evs : List Event)
    (h : Expands units (as ++ bs) evs) :
    ∃ x y, Expands units as x ∧ Expands units bs y ∧ evs = x ++ y := by
  induction as generalizing evs with
  | nil => exact ⟨[], _, .nil, h, rfl⟩
  | cons op ops ih =>
    cases h with
    | event ev tail =>
      obtain ⟨x, y, hx, hy, rfl⟩ := ih _ tail
      exact ⟨ev :: x, y, .event ev hx, hy, rfl⟩
    | imported u hu head tail =>
      obtain ⟨x, y, hx, hy, rfl⟩ := ih _ tail
      exact ⟨_, y, .imported u hu head hx, hy, (List.append_assoc ..).symm⟩

private theorem sound (units : List MacroUnit) (k : Nat) (ops : List Op) (acc evs : List Event)
    (h : expand units k ops acc = .ok evs) :
    ∃ xs, Expands units ops xs ∧ evs = acc.reverse ++ xs := by
  induction k generalizing ops acc with
  | zero =>
    cases ops <;> simp [expand] at h
    exact ⟨[], .nil, by simp [h]⟩
  | succ k ih =>
    cases ops with
    | nil => exact ⟨[], .nil, by simpa [expand] using h.symm⟩
    | cons op ops =>
      cases op with
      | event ev =>
        obtain ⟨xs, hx, he⟩ := ih ops (ev :: acc) h
        exact ⟨_, .event ev hx, by simpa using he⟩
      | includeUnit off =>
        simp only [expand] at h
        split at h
        · rename_i u hu
          obtain ⟨xs, hx, he⟩ := ih _ acc h
          obtain ⟨x, y, h1, h2, rfl⟩ := split_ops units _ _ _ hx
          exact ⟨_, .imported u hu h1 h2, he⟩
        · cases h

private theorem resume (units : List MacroUnit) (ops : List Op) (evs : List Event)
    (h : Expands units ops evs) :
    ∃ cost, ∀ k tail acc, expand units (cost + k) (ops ++ tail) acc =
      expand units k tail (evs.reverse ++ acc) := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | event ev _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun k tail acc => ?_⟩
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp [expand, hn]
  | imported u hu _ _ ih1 ih2 =>
    obtain ⟨m, hm⟩ := ih1
    obtain ⟨n, hn⟩ := ih2
    refine ⟨m + n + 1, fun k tail acc => ?_⟩
    rw [show m + n + 1 + k = (m + (n + k)) + 1 by omega]
    simp [expand, hu, hm, hn]

theorem trace_iff (units : List MacroUnit) (root : Nat) (evs : List Event) :
    (∃ k, trace units root k = .ok evs) ↔ Expands units [.includeUnit root] evs := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨xs, hx, rfl⟩ := sound units k _ [] _ h
    exact hx
  · intro h
    obtain ⟨cost, hc⟩ := resume _ _ _ h
    exact ⟨cost, by simpa [trace, expand] using hc 0 [] []⟩

theorem balanced_iff (depth : Nat) (evs : List Event) :
    balanced depth evs = true ↔ Nested depth evs := by
  constructor
  · induction evs generalizing depth with
    | nil => simp only [balanced, beq_iff_eq]; rintro rfl; exact .done
    | cons ev evs ih =>
      cases ev with
      | define _ _ => exact fun h => .define (ih _ h)
      | undefine _ _ => exact fun h => .undefine (ih _ h)
      | enter _ _ => exact fun h => .enter (ih _ h)
      | leave =>
        cases depth with
        | zero => simp [balanced]
        | succ _ => exact fun h => .leave (ih _ h)
  · intro h
    induction h <;> simp_all [balanced]

theorem validate_iff (actual expected : List Event) :
    validate actual expected = true ↔ Nested 0 actual ∧ actual = expected := by
  simp [validate, balanced_iff]

end Silmaril.Proofs.Dwarf.Macros
end
