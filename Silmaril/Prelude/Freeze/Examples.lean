module

public import Silmaril.Prelude.Freeze.Thms
public import Mathlib.Order.WithBot
public import Mathlib.Order.Sum.Order

/-! # Freeze: local examples

All instances are `local`, one section per choice, so nothing here competes with a concrete
integration.

* **Alternate targets.** `WithBot ℕ` freezes both into `ℕ` (inclusion `↑`) and into itself
  (inclusion `id`); the two instances coexist because `Dst` is an input.
* **Bottom counterexample.** With `⊥` below the defined stratum, choosing `5` for `⊥` breaks
  monotonicity, while choosing `0` keeps it: the choice is constrained by the order.
* **Isolated marker.** In `Unit ⊕ ℕ` with the disjoint-sum order, the marker is isolated, so any
  choice for it is monotone once freeze is monotone on the defined branch.
-/

@[expose] public section

namespace Silmaril.FreezeExamples

open Silmaril Silmaril.Freeze

/-- Every natural number is defined. -/
local instance : HasDefinedness ℕ := ⟨fun _ => True⟩

section WithBotTargets

local instance : HasDefinedness (WithBot ℕ) := ⟨fun x => x ≠ ⊥⟩
local instance : HasUndef (WithBot ℕ) := ⟨⊥, fun h => h rfl⟩

/-- Freeze into `ℕ`, sending `⊥` to `5`. -/
local instance : Freeze (WithBot ℕ) ℕ := ⟨fun x => x.unbotD 5⟩
/-- Freeze into `WithBot ℕ` itself, sending `⊥` to `↑0`. -/
local instance : Freeze (WithBot ℕ) (WithBot ℕ) := ⟨fun x => (x.unbotD 0 : ℕ)⟩

example : SafeInclusion ((↑) : ℕ → WithBot ℕ) := fun _ => WithBot.coe_ne_bot

example : FixesDefined (Dst := ℕ) ((↑) : ℕ → WithBot ℕ) := by
  rintro (_ | n) h
  · exact absurd rfl h
  · rfl

example : FreezesUndefTo (Src := WithBot ℕ) (5 : ℕ) := rfl

example : ResultDefined (Src := WithBot ℕ) (Dst := ℕ) := fun _ => trivial

example (n : ℕ) : (freeze ((n : WithBot ℕ)) : ℕ) = n :=
  freeze_inclusion WithBot.coe_injective (fun _ => WithBot.coe_ne_bot) (by
    rintro (_ | m) h
    · exact absurd rfl h
    · rfl) n

example : FixesDefined (Dst := WithBot ℕ) (id : WithBot ℕ → WithBot ℕ) := by
  rintro (_ | n) h
  · exact absurd rfl h
  · rfl

example : FreezesUndefTo (Src := WithBot ℕ) ((0 : ℕ) : WithBot ℕ) := rfl

example : ResultDefined (Src := WithBot ℕ) (Dst := WithBot ℕ) := fun _ => WithBot.coe_ne_bot

/-- Freezing into `ℕ` keeps defined values defined and makes `⊥` defined. -/
example : PreservesDefined (freeze : WithBot ℕ → ℕ) ∧
    ¬ PreservesUndefined (freeze : WithBot ℕ → ℕ) :=
  ⟨ResultDefined.preservesDefined (fun _ => trivial),
    ResultDefined.not_preservesUndefined (fun _ => trivial)⟩

/-- `⊥ ≤ ↑0` but `5 ≰ 0`: the marker's choice breaks monotonicity. -/
example : ¬ Monotone (freeze : WithBot ℕ → ℕ) := fun h =>
  absurd (h (bot_le : (⊥ : WithBot ℕ) ≤ (0 : ℕ))) (by decide)

/-- The same failure, through the general constraint. -/
example : ¬ Monotone (freeze : WithBot ℕ → ℕ) := fun h =>
  absurd (le_freeze_of_belowDefined h (fun _ _ => bot_le) (c := 5) rfl
    (s := ((0 : ℕ) : WithBot ℕ)) WithBot.coe_ne_bot) (by decide)

end WithBotTargets

section WithBotZero

local instance : Freeze (WithBot ℕ) ℕ := ⟨fun x => x.unbotD 0⟩

/-- Choosing `0` for `⊥` is monotone. -/
example : Monotone (freeze : WithBot ℕ → ℕ) := by
  rintro (_ | a) (_ | b) h
  · exact le_rfl
  · exact Nat.zero_le _
  · exact absurd h (WithBot.not_coe_le_bot _)
  · exact WithBot.coe_le_coe.1 h

end WithBotZero

section IsolatedMarker

local instance : HasDefinedness (Unit ⊕ ℕ) := ⟨fun x => x.isRight⟩
local instance : HasUndef (Unit ⊕ ℕ) := ⟨.inl (), by simp [IsUndefined, IsDefined]⟩

/-- The freeze sending the isolated marker to an arbitrary `c`. -/
@[instance_reducible] def freezeSum (c : ℕ) : Freeze (Unit ⊕ ℕ) ℕ :=
  ⟨Sum.elim (fun _ => c) id⟩

/-- Every choice `c` is monotone: the isolated marker imposes no cross-stratum constraint. -/
theorem freezeSum_monotone (c : ℕ) : Monotone (freezeSum c).freeze := by
  refine @monotone_of_undef_isolated _ _ _ _ _ _ (freezeSum c) ?_ ?_ ?_
  · rintro (_ | a) (_ | b) ha hb <;> simp_all [IsUndefined, IsDefined]
  · rintro (_ | n) hne
    · exact absurd rfl hne
    · exact ⟨Sum.not_inl_le_inr, Sum.not_inr_le_inl⟩
  · rintro (_ | a) ha (_ | b) hb h
    · simp [IsDefined] at ha
    · simp [IsDefined] at ha
    · simp [IsDefined] at hb
    · exact Sum.inr_le_inr_iff.1 h

end IsolatedMarker

end Silmaril.FreezeExamples
