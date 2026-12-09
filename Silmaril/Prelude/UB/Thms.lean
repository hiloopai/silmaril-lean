module

public import Silmaril.Prelude.UB.Defs

/-! # Facts about the UB tag, `fold` and assertions

* **Recognition.** `HasUB.isUB_ub`, `not_noUB_ub`; on `UB α`, `UB.isUB_iff`, `UB.noUB_iff`,
  `UB.uniqueUB`.
* **Join.** `UB.flatten` is unital and associative, and natural in `map`:
  `flatten_ok`, `flatten_map_ok`, `flatten_flatten`, `flatten_map`; `map_id`, `map_comp`.
  `map` is a lawful `Functor UB` (`fmap_eq_map`, `instLawfulFunctor`).
* **Fold.** `UB.fold_ok` (unit), `UB.fold_flatten` (`fold ∘ flatten = fold ∘ map fold`), and
  `UB.fold_eq_flatten` on `UB (UB β)`. `fold` preserves recognition exactly:
  `UB.isUB_fold_iff`.
* **Assertions.** For `P a` and `¬ P a`: `assert_pos`, `assert_neg`, `assert'_pos`,
  `assert'_neg`, `assertOn_pos`, `assertOn_neg`; characterisations `assert_eq_ok_iff`,
  `assert_eq_ub_iff`, `assert'_eq_ok_iff`, `assert'_eq_ub_iff`; `assert'_eq_assert`.
  `UB.isUB_assert_iff` (the tag records the failed check only) against `noUB_assertOn_iff`
  (`assertOn` also keeps a UB payload).
-/

@[expose] public section

namespace Silmaril

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

theorem HasUB.isUB_ub [RecognizesUB α] [HasUB α] : IsUB (HasUB.ub : α) := HasUB.ub_isUB

theorem not_noUB_ub [RecognizesUB α] [HasUB α] : ¬ NoUB (HasUB.ub : α) :=
  fun h => h HasUB.ub_isUB

@[simp] theorem noUB_iff [RecognizesUB α] {a : α} : NoUB a ↔ ¬ IsUB a := Iff.rfl

namespace UB

/-! ## Recognition on the tag -/

@[simp] theorem isUB_iff {x : UB α} : IsUB x ↔ x = ub := Iff.rfl
@[simp] theorem hasUB_ub : (HasUB.ub : UB α) = ub := rfl

theorem isUB_ub : IsUB (ub : UB α) := rfl
theorem not_isUB_ok (a : α) : ¬ IsUB (ok a) := nofun
theorem noUB_ok (a : α) : NoUB (ok a) := nofun

theorem noUB_iff' {x : UB α} : NoUB x ↔ ∃ a, x = ok a := by
  cases x <;> simp

theorem uniqueUB : UniqueUB (UB α) := fun _ _ ha hb => ha.trans hb.symm

/-! ## Constructors and map -/

theorem ok_injective : Function.Injective (ok : α → UB α) := fun _ _ h => UB.ok.inj h

@[simp] theorem ok_inj {a b : α} : ok a = ok b ↔ a = b := ok_injective.eq_iff

@[simp] theorem ok_ne_ub (a : α) : ok a ≠ ub := nofun
@[simp] theorem ub_ne_ok (a : α) : ub ≠ ok a := nofun

@[simp] theorem map_ok (f : α → β) (a : α) : (ok a).map f = ok (f a) := rfl
@[simp] theorem map_ub (f : α → β) : (ub : UB α).map f = ub := rfl

@[simp] theorem map_id' (x : UB α) : x.map id = x := by cases x <;> rfl
theorem map_id : map (id : α → α) = id := funext map_id'

@[simp] theorem map_map (g : β → γ) (f : α → β) (x : UB α) :
    (x.map f).map g = x.map (g ∘ f) := by cases x <;> rfl
theorem map_comp (g : β → γ) (f : α → β) : map (g ∘ f) = map g ∘ map f :=
  funext fun x => (map_map g f x).symm

@[simp] theorem fmap_eq_map {α β : Type u} (f : α → β) (x : UB α) : f <$> x = x.map f := rfl

instance instLawfulFunctor : LawfulFunctor UB where
  map_const := rfl
  id_map x := map_id' x
  comp_map g h x := (map_map h g x).symm

@[simp] theorem equivOption_ok (a : α) : equivOption (ok a) = some a := rfl
@[simp] theorem equivOption_ub : equivOption (ub : UB α) = none := rfl

/-! ## The join -/

@[simp] theorem flatten_ok (x : UB α) : flatten (ok x) = x := rfl
@[simp] theorem flatten_ub : flatten (ub : UB (UB α)) = ub := rfl

@[simp] theorem flatten_map_ok (x : UB α) : flatten (x.map ok) = x := by cases x <;> rfl

theorem flatten_flatten (x : UB (UB (UB α))) :
    flatten (flatten x) = flatten (x.map flatten) := by
  cases x <;> rfl

theorem flatten_map (f : α → β) (x : UB (UB α)) :
    (flatten x).map f = flatten (x.map (map f)) := by
  cases x <;> rfl

/-! ## Fold -/

section Fold

variable [RecognizesUB α] [HasUB α]

@[simp] theorem fold_ok (a : α) : fold (ok a) = a := rfl
@[simp] theorem fold_ub : fold (ub : UB α) = HasUB.ub := rfl

/-- `fold` is an algebra for `flatten`: folding the inner layer first or joining first agree. -/
theorem fold_flatten (x : UB (UB α)) : fold (flatten x) = fold (x.map fold) := by
  cases x <;> rfl

/-- `fold` recognises UB exactly when the tag is `.ub` or the payload is already UB. -/
theorem isUB_fold_iff {x : UB α} : IsUB (fold x) ↔ x = ub ∨ ∃ a, x = ok a ∧ IsUB a := by
  cases x with
  | ok a => simp
  | ub => simpa using HasUB.ub_isUB

end Fold

/-- On a nested tag with the canonical recognition and marker, `fold` is `flatten`. -/
theorem fold_eq_flatten (x : UB (UB β)) : fold x = flatten x := by cases x <;> rfl

/-! ## Assertions -/

section Assert

variable (P : α → Prop) (a : α)

theorem assert_pos [Decidable (P a)] (h : P a) : assert P a = ok a := ite_eq_left h
theorem assert_neg [Decidable (P a)] (h : ¬ P a) : assert P a = ub := ite_eq_right h

theorem assert'_pos (h : P a) : assert' P a = ok a := by
  classical exact ite_eq_left h
theorem assert'_neg (h : ¬ P a) : assert' P a = ub := by
  classical exact ite_eq_right h

variable {P a}

@[simp] theorem assert_eq_ok_iff [Decidable (P a)] {b : α} :
    assert P a = ok b ↔ P a ∧ a = b := by
  unfold assert; split <;> simp [*]

@[simp] theorem assert_eq_ub_iff [Decidable (P a)] : assert P a = ub ↔ ¬ P a := by
  unfold assert; split <;> simp [*]

/-- The tag records the failed check only: it does not look inside `a`. -/
theorem isUB_assert_iff [Decidable (P a)] : IsUB (assert P a) ↔ ¬ P a := assert_eq_ub_iff

theorem assert'_eq_ok_iff : assert' P a = ok a ↔ P a := by
  by_cases h : P a <;> simp [assert'_pos, assert'_neg, h]

theorem assert'_eq_ub_iff : assert' P a = ub ↔ ¬ P a := by
  by_cases h : P a <;> simp [assert'_pos, assert'_neg, h]

/-- With a decision procedure at hand, the classical assertion is the constructive one. -/
theorem assert'_eq_assert [Decidable (P a)] : assert' P a = assert P a := by
  by_cases h : P a
  · rw [assert'_pos P a h, assert_pos P a h]
  · rw [assert'_neg P a h, assert_neg P a h]

end Assert

end UB

/-! ## `assertOn` -/

section AssertOn

variable [RecognizesUB α] [HasUB α] (P : α → Prop) (a : α)

theorem assertOn_pos [Decidable (P a)] (h : P a) : assertOn P a = a := by
  simp [assertOn, UB.assert_pos P a h]

theorem assertOn_neg [Decidable (P a)] (h : ¬ P a) : assertOn P a = HasUB.ub := by
  simp [assertOn, UB.assert_neg P a h]

theorem assertOn'_pos (h : P a) : assertOn' P a = a := by
  simp [assertOn', UB.assert'_pos P a h]

theorem assertOn'_neg (h : ¬ P a) : assertOn' P a = HasUB.ub := by
  simp [assertOn', UB.assert'_neg P a h]

variable {P a}

theorem isUB_assertOn_of_not [Decidable (P a)] (h : ¬ P a) : IsUB (assertOn P a) := by
  rw [assertOn_neg P a h]; exact HasUB.ub_isUB

/-- `assertOn` is free of UB exactly when the check passes and the payload was free of UB. -/
theorem noUB_assertOn_iff [Decidable (P a)] : NoUB (assertOn P a) ↔ P a ∧ NoUB a := by
  by_cases h : P a
  · simp [assertOn_pos P a h, h]
  · simp only [assertOn_neg P a h, h, false_and, iff_false]
    exact not_noUB_ub

theorem assertOn'_eq_assertOn [Decidable (P a)] : assertOn' P a = assertOn P a := by
  simp [assertOn', assertOn, UB.assert'_eq_assert]

end AssertOn

end Silmaril
