module

public import Silmaril.Prelude.Definedness.Thms
public import Mathlib.Order.WithBot
public import Mathlib.Order.Sum.Order

/-! # Definedness: local examples

Each carrier gets its definedness and marker as `local instance`s inside its own section, so no
global instance is declared and none competes with a later concrete integration.

* `WithBot ℕ`, marker `⊥`: a global bottom (and below the defined stratum), not isolated.
* `WithTop ℕ`, marker `⊤`: a global top.
* `Unit ⊕ ℕ` with Mathlib's disjoint-sum order, marker `inl ()`: isolated, neither bottom
  nor top.
* `Bool ⊕ ℕ`, undefined values `inl b`: `inl false` is incomparable with the defined stratum but
  not isolated, since it is below `inl true`. Without uniqueness, relative incomparability does
  not give global isolation.
* `Unit` with nothing defined: the marker is bottom, top and isolated at once, and the relative
  predicates hold vacuously.
-/

@[expose] public section

namespace Silmaril.DefinednessExamples

open Silmaril

section WithBotNat

local instance : HasDefinedness (WithBot ℕ) := ⟨fun x => x ≠ ⊥⟩
local instance : HasUndef (WithBot ℕ) := ⟨⊥, fun h => h rfl⟩

example : UniqueUndefined (WithBot ℕ) := fun a b (ha : ¬ a ≠ ⊥) (hb : ¬ b ≠ ⊥) => by
  simp_all

example : IsBot (undef : WithBot ℕ) := fun _ => bot_le

example : BelowDefined (undef : WithBot ℕ) := IsBot.belowDefined fun _ => bot_le

example : ¬ IsIsolated (undef : WithBot ℕ) := fun h =>
  (h (0 : ℕ) WithBot.coe_ne_bot).1 bot_le

/-- `WithBot.map` preserves both strata. -/
example : PreservesDefinedness (WithBot.map Nat.succ) :=
  preservesDefinedness_iff.2 fun a => by cases a <;> simp [IsDefined]

/-- A map that preserves undefinedness into a type with a unique undefined value fixes the
marker. -/
example : WithBot.map Nat.succ (undef : WithBot ℕ) = undef :=
  PreservesUndefined.map_undef (fun a (ha : ¬ a ≠ ⊥) => by simp_all [IsDefined])
    (fun a b (ha : ¬ a ≠ ⊥) (hb : ¬ b ≠ ⊥) => by simp_all)

end WithBotNat

/-- Definedness given by explicit predicates, with no instance in scope. -/
example : PreservesDefinednessBy (fun n : ℕ => n ≠ 0) (fun b : Bool => b = true)
    (fun n => decide (n ≠ 0)) :=
  preservesDefinednessBy_iff.2 fun n => by simp

/-- Definedness given by bare predicates as anonymous instances. -/
example : @PreservesDefined ℕ (WithBot ℕ) ⟨fun _ => True⟩ ⟨(· ≠ ⊥)⟩ (↑) :=
  (preservesDefined_mk_iff _ _ _).2 fun _ _ => WithBot.coe_ne_bot

section WithTopNat

local instance : HasDefinedness (WithTop ℕ) := ⟨fun x => x ≠ ⊤⟩
local instance : HasUndef (WithTop ℕ) := ⟨⊤, fun h => h rfl⟩

example : IsTop (undef : WithTop ℕ) := fun _ => le_top

example : AboveDefined (undef : WithTop ℕ) := IsTop.aboveDefined fun _ => le_top

end WithTopNat

section IsolatedSum

local instance : HasDefinedness (Unit ⊕ ℕ) := ⟨fun x => x.isRight⟩
local instance : HasUndef (Unit ⊕ ℕ) := ⟨.inl (), by simp [IsUndefined, IsDefined]⟩

theorem sum_uniqueUndefined : UniqueUndefined (Unit ⊕ ℕ) := by
  rintro (_ | a) (_ | b) ha hb <;> simp_all [IsUndefined, IsDefined]

theorem sum_isIsolated : IsIsolated (undef : Unit ⊕ ℕ) := by
  rintro (_ | n) hne
  · exact absurd rfl hne
  · exact ⟨Sum.not_inl_le_inr, Sum.not_inr_le_inl⟩

/-- The same fact, read off the relative statement through uniqueness. -/
example : IsIsolated (undef : Unit ⊕ ℕ) :=
  (isIsolated_iff_incomparableDefined sum_uniqueUndefined undef_not_defined).2 <| by
    rintro (_ | n) h
    · simp [IsDefined] at h
    · exact ⟨Sum.not_inl_le_inr, Sum.not_inr_le_inl⟩

example : ¬ IsBot (undef : Unit ⊕ ℕ) := fun h => Sum.not_inl_le_inr (h (.inr 0))

example : ¬ IsTop (undef : Unit ⊕ ℕ) := fun h => Sum.not_inr_le_inl (h (.inr 0))

end IsolatedSum

section TwoUndefined

local instance : HasDefinedness (Bool ⊕ ℕ) := ⟨fun x => x.isRight⟩

/-- `inl false` is incomparable with every defined value. -/
example : IncomparableDefined (.inl false : Bool ⊕ ℕ) := by
  rintro (_ | n) h
  · simp [IsDefined] at h
  · exact ⟨Sum.not_inl_le_inr, Sum.not_inr_le_inl⟩

/-- … but it is not isolated: a second undefined value lies above it. -/
example : ¬ IsIsolated (.inl false : Bool ⊕ ℕ) := fun h =>
  (h (.inl true) (by simp)).1 (Sum.inl_le_inl_iff.2 (by decide))

example : ¬ UniqueUndefined (Bool ⊕ ℕ) := fun h =>
  absurd (h (.inl false) (.inl true) (by simp [IsUndefined, IsDefined])
    (by simp [IsUndefined, IsDefined])) (by simp)

end TwoUndefined

section OnlyMarker

local instance : HasDefinedness Unit := ⟨fun _ => False⟩
local instance : HasUndef Unit := ⟨(), id⟩

example : NoneDefined Unit := fun _ h => h

example : NoneDefined Unit ∧ UniqueUndefined Unit :=
  subsingleton_iff_noneDefined_uniqueUndefined.1 inferInstance

example : IsBot (undef : Unit) ∧ IsTop (undef : Unit) ∧ IsIsolated (undef : Unit) :=
  isBot_isTop_isIsolated_of_subsingleton _

example : BelowDefined (undef : Unit) ∧ AboveDefined (undef : Unit) ∧
    IncomparableDefined (undef : Unit) :=
  NoneDefined.relative (fun _ h => h) _

end OnlyMarker

/-- A chosen marker is incompatible with every value being defined. -/
example {α : Type} [HasDefinedness α] [HasUndef α] : ¬ AllDefined α := not_allDefined

end Silmaril.DefinednessExamples
