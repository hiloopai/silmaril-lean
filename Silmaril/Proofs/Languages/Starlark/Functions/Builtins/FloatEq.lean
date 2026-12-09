module

public import Silmaril.Languages.Starlark.Functions.Builtins.FloatEq.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.FloatEq

open Silmaril.Languages.Starlark Lists
open Silmaril.Languages.Starlark.Functions.Builtins.FloatEq

theorem compare_iff (x y : UInt64) : compareBits x y = true ↔ Near x y := by
  by_cases left : (0x7ff0000000000000 : UInt64) < Binary64.abs x <;>
    by_cases right : (0x7ff0000000000000 : UInt64) < Binary64.abs y <;>
      simp [compareBits, isNaN, Near, left, right, beq_iff_eq, or_assoc]

private theorem absent {value : Lists.Value} : floatBits? value = none ↔ ∀ x, value ≠ .scalar (.float x) := by
  cases value with
  | scalar atom => cases atom <;> simp [floatBits?]
  | _ => simp [floatBits?]

private theorem present {value : Lists.Value} {bits : UInt64} :
    floatBits? value = some bits → value = .scalar (.float bits) := by
  cases value with
  | scalar atom => cases atom <;> simp [floatBits?]
  | _ => simp [floatBits?]

theorem pair_iff (left right : Lists.Value) (out : Except Lists.Error Lists.Value) :
    ChecksPair left right out ↔ pair left right = out := by
  constructor
  · intro checked
    cases checked with
    | first bad => simp [pair, absent.mpr bad]
    | @second x right bad =>
      simp only [pair, show floatBits? (.scalar (.float x)) = some x from rfl, absent.mpr bad]
    | both h =>
      have same := (Bool.eq_iff_iff.mpr ((compare_iff ..).trans h.symm))
      simp [pair, floatBits?, same]
  · intro result
    cases test : floatBits? left with
    | none =>
      have same : out = .error (.floatEqArgument 1 left) := by
        simpa [pair, test] using result.symm
      rw [same]
      exact .first (absent.mp test)
    | some x =>
      have eq := present test
      subst left
      cases testRight : floatBits? right with
      | none =>
        have same : out = .error (.floatEqArgument 2 right) := by
          simpa only [pair, show floatBits? (.scalar (.float x)) = some x from rfl, testRight]
            using result.symm
        rw [same]
        exact .second (absent.mp testRight)
      | some y =>
        have eq := present testRight
        subst right
        have same : out = .ok (.scalar (.bool (compareBits x y))) := by
          simpa [pair, floatBits?] using result.symm
        rw [same]
        exact .both (compare_iff ..)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.FloatEq
