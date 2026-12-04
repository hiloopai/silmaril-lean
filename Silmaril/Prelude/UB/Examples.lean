module

public import Silmaril.Prelude.UB.Thms

/-! # Examples: the UB tag, `fold` and assertions

`UB.assert` recognises a failed check only. `assertOn` returns its payload unchanged on success,
so a payload that was already UB stays UB.
-/

public section

namespace Silmaril.UBExamples

open Silmaril

/-! ## Recognition is decidable on the tag -/

example : IsUB (UB.ub : UB Nat) := by decide
example : NoUB (UB.ok 3 : UB Nat) := by decide
example : UniqueUB (UB Nat) := UB.uniqueUB

/-! ## Join and fold -/

example : UB.flatten (UB.ok (UB.ok 3) : UB (UB Nat)) = .ok 3 := rfl
example : UB.flatten (UB.ok UB.ub : UB (UB Nat)) = .ub := rfl
example (x : UB (UB Nat)) : UB.fold x = UB.flatten x := UB.fold_eq_flatten x

/-! ## Assertions on a payload -/

example : UB.assert (· < 5) 3 = .ok 3 := by decide
example : UB.assert (· < 5) 7 = .ub := by decide
example : UB.assert' (fun n : Nat => n < 5) 3 = .ok 3 := UB.assert'_pos _ _ (by decide)
example (P : Nat → Prop) (a : Nat) : UB.assert' P a = .ub ↔ ¬ P a := UB.assert'_eq_ub_iff

/-! ## `UB.assert` against `assertOn`

Take payloads in `UB Nat`, where `.ub` is itself UB. The predicate below accepts every payload.
The tag `UB.assert` reports no UB, because the check passed; `assertOn` returns the payload, which
was UB already. -/

example : NoUB (UB.assert (fun _ : UB Nat => True) .ub) := by decide
example : IsUB (assertOn (fun _ : UB Nat => True) .ub) := by decide
example : assertOn (fun x : UB Nat => x ≠ .ub) (.ok 2) = .ok 2 := by decide
example : assertOn (fun x : UB Nat => x = .ok 1) (.ok 2) = .ub := by decide
example (P : UB Nat → Prop) (a : UB Nat) [Decidable (P a)] :
    NoUB (assertOn P a) ↔ P a ∧ NoUB a :=
  noUB_assertOn_iff

end Silmaril.UBExamples
