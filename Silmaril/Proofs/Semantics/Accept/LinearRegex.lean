module

public import Silmaril.Semantics.Accept.LinearRegex.Defs

@[expose] public section

namespace Silmaril.Proofs.Semantics.Accept.LinearRegex

open Silmaril.Accept.LinearRegex

variable {α : Type}

private def Extends (p : Piece α) (P : List α → Prop) (input : List α) : Prop :=
  ∃ word tail, input = word ++ tail ∧ p.Matches word ∧ P tail

private theorem nil_extends (p : Piece α) (P : List α → Prop) :
    Extends p P [] ↔ (p.count = .star ∨ p.count = .optional) ∧ P [] := by
  rcases p with ⟨test, count⟩
  cases count <;> simp [Extends, Piece.Matches]
  · exact ⟨fun ⟨_, _, ⟨_, rfl⟩, _, h⟩ => h,
      fun h => ⟨[], [], ⟨rfl, rfl⟩, .inl rfl, h⟩⟩
  · exact ⟨fun ⟨_, _, ⟨_, rfl⟩, _, h⟩ => h,
      fun h => ⟨[], [], ⟨rfl, rfl⟩, .nil, h⟩⟩

private theorem repeats_cons {p : α → Bool} {c : α} {w : List α} :
    Repeats p (c :: w) ↔ p c = true ∧ Repeats p w :=
  ⟨fun h => by cases h with | cons a b => exact ⟨a, b⟩,
    fun ⟨a, b⟩ => .cons a b⟩

private theorem star_tail (p : α → Bool) (P : List α → Prop) (cs : List α) :
    Extends ⟨p, .star⟩ P cs ↔ P cs ∨ Extends ⟨p, .plus⟩ P cs := by
  constructor
  · rintro ⟨(_ | ⟨c, w⟩), tail, eq, hp, ht⟩
    · exact .inl (by simpa using eq ▸ ht)
    · exact .inr ⟨c :: w, tail, eq, ⟨List.cons_ne_nil _ _, hp⟩, ht⟩
  · rintro (h | ⟨w, tail, eq, ⟨_, hp⟩, ht⟩)
    · exact ⟨[], cs, rfl, .nil, h⟩
    · exact ⟨w, tail, eq, hp, ht⟩

private theorem cons_extends (p : Piece α) (P : List α → Prop) (c : α) (cs : List α) :
    Extends p P (c :: cs) ↔ match p.count with
      | .one => p.accepts c = true ∧ P cs
      | .optional => P (c :: cs) ∨ (p.accepts c = true ∧ P cs)
      | .star => P (c :: cs) ∨ (p.accepts c = true ∧ Extends p P cs)
      | .plus => p.accepts c = true ∧ (P cs ∨ Extends p P cs) := by
  rcases p with ⟨test, count⟩
  cases count with
  | one =>
    constructor
    · rintro ⟨_, _, eq, ⟨d, rfl, hd⟩, ht⟩
      simp at eq; obtain ⟨rfl, rfl⟩ := eq; exact ⟨hd, ht⟩
    · rintro ⟨hc, ht⟩
      exact ⟨[c], cs, rfl, ⟨c, rfl, hc⟩, ht⟩
  | optional =>
    constructor
    · rintro ⟨word, tail, eq, hw, ht⟩
      rcases hw with (rfl | ⟨d, rfl, hd⟩)
      · exact .inl (eq ▸ ht)
      · simp at eq; obtain ⟨rfl, rfl⟩ := eq; exact .inr ⟨hd, ht⟩
    · rintro (h | ⟨hc, ht⟩)
      · exact ⟨[], c :: cs, rfl, .inl rfl, h⟩
      · exact ⟨[c], cs, rfl, .inr ⟨c, rfl, hc⟩, ht⟩
  | star =>
    constructor
    · rintro ⟨(_ | ⟨d, w⟩), tail, eq, hw, ht⟩
      · exact .inl (eq ▸ ht)
      · simp at eq; obtain ⟨rfl, eq⟩ := eq
        obtain ⟨hc, hw⟩ := repeats_cons.mp hw
        exact .inr ⟨hc, w, tail, eq, hw, ht⟩
    · rintro (h | ⟨hc, w, tail, eq, hw, ht⟩)
      · exact ⟨[], c :: cs, rfl, .nil, h⟩
      · exact ⟨c :: w, tail, congrArg (c :: ·) eq, .cons hc hw, ht⟩
  | plus =>
    change Extends ⟨test, .plus⟩ P (c :: cs) ↔
      test c = true ∧ (P cs ∨ Extends ⟨test, .plus⟩ P cs)
    rw [← star_tail]
    constructor
    · rintro ⟨(_ | ⟨d, w⟩), tail, eq, ⟨hn, hw⟩, ht⟩
      · exact (hn rfl).elim
      · simp at eq; obtain ⟨rfl, eq⟩ := eq
        obtain ⟨hc, hw⟩ := repeats_cons.mp hw
        exact ⟨hc, w, tail, eq, hw, ht⟩
    · rintro ⟨hc, w, tail, eq, hw, ht⟩
      exact ⟨c :: w, tail, congrArg (c :: ·) eq, ⟨List.cons_ne_nil _ _, .cons hc hw⟩, ht⟩

private def Models (P : List α → Prop) : List α → Bool → List (α × Bool) → Prop
  | [], b, [] => b = true ↔ P []
  | c :: cs, b, (d, next) :: rest =>
    c = d ∧ (b = true ↔ P (c :: cs)) ∧ Models P cs next rest
  | _, _, _ => False

private theorem head_models {P : List α → Prop} {input : List α} {b : Bool}
    {cs : List (α × Bool)} (h : Models P input b cs) : b = true ↔ P input := by
  cases input <;> cases cs with
  | nil => first | exact h | exact h.elim
  | cons pair rest => first | exact h.elim | obtain ⟨d, next⟩ := pair; exact h.2.1

private theorem base_models (endAnchor : Bool) (input : List α) :
    Models (Accepts endAnchor []) input (base endAnchor input).1 (base endAnchor input).2 := by
  induction input with
  | nil => simp [Models, Accepts, base]
  | cons c cs ih => cases endAnchor <;> simp_all [base, Models, Accepts]

private theorem scan_models (p : Piece α) (P : List α → Prop) (input : List α)
    (here : Bool) (cs : List (α × Bool)) (h : Models P input here cs) :
    Models (Extends p P) input (scan p here cs).1 (scan p here cs).2 := by
  induction input generalizing here cs with
  | nil =>
    cases cs with
    | nil =>
      have hb := head_models h
      rcases p with ⟨test, count⟩
      cases count <;> simp [scan, Models, nil_extends, hb]
    | cons _ _ => exact h.elim
  | cons c input ih =>
    cases cs with
    | nil => exact h.elim
    | cons row rest =>
      obtain ⟨d, next⟩ := row
      obtain ⟨rfl, hh, ht⟩ := h
      have hp := ih next rest ht
      have hn := head_models ht
      have hr := head_models hp
      change _ ∧ _ ∧ _
      refine ⟨rfl, ?_, hp⟩
      rw [cons_extends]
      rcases p with ⟨test, count⟩
      cases count <;> simp only [scan, Bool.and_eq_true, Bool.or_eq_true, hh, hn, hr]

private theorem table_models (endAnchor : Bool) (pieces : List (Piece α)) (input : List α) :
    Models (Accepts endAnchor pieces) input (table endAnchor pieces input).1
      (table endAnchor pieces input).2 := by
  induction pieces with
  | nil => exact base_models _ _
  | cons p ps ih => exact scan_models p _ input _ _ ih

theorem search_iff (left right : Bool) (pieces : List (Piece α)) (input : List α) :
    search left right pieces input = true ↔ Accepts right (searchPieces left pieces) input :=
  head_models (table_models right (searchPieces left pieces) input)

private theorem repeats_all (word : List α) : Repeats (fun _ => true) word := by
  induction word with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

theorem unanchored_iff (right : Bool) (pieces : List (Piece α)) (input : List α) :
    search false right pieces input = true ↔
      ∃ skipped tail, input = skipped ++ tail ∧ Accepts right pieces tail := by
  rw [search_iff]
  exact ⟨fun ⟨a, b, eq, _, h⟩ => ⟨a, b, eq, h⟩,
    fun ⟨a, b, eq, h⟩ => ⟨a, b, eq, repeats_all a, h⟩⟩

end Silmaril.Proofs.Semantics.Accept.LinearRegex
