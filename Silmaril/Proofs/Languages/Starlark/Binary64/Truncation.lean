module

public import Silmaril.Languages.Starlark.Binary64.Truncation.Operational.Defs
import Silmaril.Languages.Starlark.Binary64.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Binary64

open Silmaril.Languages.Starlark.Binary64

set_option exponentiation.threshold 1100 in
theorem unitsTruncateTo_iff (units integer : Int) :
    UnitsTruncateTo units integer ↔ truncateUnits units = integer := by
  have scalePos : (0 : Nat) < 2 ^ 1074 := Nat.two_pow_pos 1074
  constructor
  · rintro ⟨magnitude, lower, upper, rfl⟩
    have lo := (Nat.le_div_iff_mul_le scalePos).mpr lower
    have hi := (Nat.div_lt_iff_lt_mul scalePos).mpr upper
    have quotient : units.natAbs / 2 ^ 1074 = magnitude :=
      Nat.le_antisymm (Nat.le_of_lt_succ hi) lo
    rw [truncateUnits, quotient]
  · intro computed
    have lower := (Nat.le_div_iff_mul_le scalePos).mp (Nat.le_refl (units.natAbs / 2 ^ 1074))
    have upper := (Nat.div_lt_iff_lt_mul scalePos).mp (Nat.lt_succ_self (units.natAbs / 2 ^ 1074))
    exact ⟨_, lower, upper, computed.symm⟩

private theorem truncates_eq {bits : UInt64} {out : Except TruncationError Int} (ran : TruncatesInt bits out) :
    truncateInt bits = out := by
  cases ran with
  | finite decoded rounded =>
    simp [truncateInt, (decodes_iff_decode ..).mp decoded, (unitsTruncateTo_iff ..).mp rounded]
  | negativeInfinity decoded | positiveInfinity decoded | nan decoded =>
    simp [truncateInt, (decodes_iff_decode ..).mp decoded]

private theorem truncates_run (bits : UInt64) : TruncatesInt bits (truncateInt bits) := by
  cases decoded : decode bits with
  | finite units =>
    simpa only [truncateInt, decoded] using
      TruncatesInt.finite ((decodes_iff_decode ..).mpr decoded) ((unitsTruncateTo_iff units _).mpr rfl)
  | negativeInfinity =>
    simpa only [truncateInt, decoded] using TruncatesInt.negativeInfinity ((decodes_iff_decode ..).mpr decoded)
  | positiveInfinity =>
    simpa only [truncateInt, decoded] using TruncatesInt.positiveInfinity ((decodes_iff_decode ..).mpr decoded)
  | nan =>
    simpa only [truncateInt, decoded] using TruncatesInt.nan ((decodes_iff_decode ..).mpr decoded)

theorem truncatesInt_iff (bits : UInt64) (out : Except TruncationError Int) :
    TruncatesInt bits out ↔ truncateInt bits = out :=
  ⟨truncates_eq, fun computed => computed ▸ truncates_run bits⟩

end Silmaril.Proofs.Languages.Starlark.Binary64
