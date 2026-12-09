module

public import Silmaril.Logic.ACL2.Standard.BitUpdate.Defs
public import Silmaril.Logic.ACL2.Standard.BitSelection.Source
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Standard.BitUpdate

open Silmaril.Logic.ACL2.Standard Object

theorem logmask_eq (width : Object) :
    logmask width = (integer (-1)).binaryAdd (BitSelection.Source.expt2 width) := by
  let size : Nat := 2 ^ width.natRank
  have add := Rat.intCast_add (-1) (size : Int)
  change Rat.ofInt (-1 + (size : Int)) = Rat.ofInt (-1) + Rat.ofInt (size : Int) at add
  change integer ((size - 1 : Nat) : Int) =
    ofParts (Rat.ofInt (-1) + Rat.ofInt (size : Int)) (0 + 0)
  rw [Int.natCast_sub (Nat.two_pow_pos _), ← add, Rat.add_zero, ofParts_zero]
  change integer ((size : Int) + -1) = integer (-1 + (size : Int))
  rw [Int.add_comm]

private theorem ash_nfix_integerFix (x low : Object) :
    (x.ash low.nfix).integerFix = x.integerFix.shiftLeft low.natRank := by
  simp [ash, nfix]

private theorem natRank_nfix (width : Object) : width.nfix.natRank = width.natRank := by
  change (Int.ofNat width.natRank).toNat = width.natRank
  simp

private theorem loghead_fixed (width x : Object) : loghead width.nfix x.ifix = loghead width x := by
  simp only [loghead, natRank_nfix, ← integer_integerFix x, integerFix_integer]

private theorem testBit_shifted_logmask (width low : Object) (i : Nat) :
    ((logmask width).integerFix.shiftLeft low.natRank).testBit i =
      (decide (low.natRank ≤ i) && decide (i - low.natRank < width.natRank)) := by
  change ((2 ^ width.natRank - 1) <<< low.natRank).testBit i = _
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem partInstallWidthLow_testBit (value packed width low : Object) (i : Nat) :
    (partInstallWidthLow value packed width low).integerFix.testBit i =
      if low.natRank ≤ i ∧ i - low.natRank < width.natRank then
        (loghead width value).integerFix.testBit (i - low.natRank)
      else packed.integerFix.testBit i := by
  have mask : logmask width.nfix = logmask width := by simp only [logmask, natRank_nfix]
  obtain ⟨replacement, hr⟩ := Int.eq_ofNat_of_zero_le (loghead_range width value).1
  have bound : replacement < 2 ^ width.natRank := by
    have h := (loghead_range width value).2
    rw [hr] at h
    exact_mod_cast h
  simp only [partInstallWidthLow, mask, loghead_fixed, binaryLogior, binaryLogand, lognot,
    integerFix_integer, ash_nfix_integerFix, ← integer_integerFix packed, Int.testBit_lor,
    Int.testBit_land, Int.testBit_lnot, testBit_shifted_logmask, hr]
  change (packed.integerFix.testBit i &&
      !(decide (low.natRank ≤ i) && decide (i - low.natRank < width.natRank)) ||
      (replacement <<< low.natRank).testBit i) =
    if low.natRank ≤ i ∧ i - low.natRank < width.natRank then
      replacement.testBit (i - low.natRank)
    else packed.integerFix.testBit i
  by_cases lower : low.natRank ≤ i
  · by_cases upper : i - low.natRank < width.natRank
    · simp [lower, upper, Nat.testBit_shiftLeft]
    · have out : replacement.testBit (i - low.natRank) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le bound
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt upper)))
      simp [lower, upper, out, Nat.testBit_shiftLeft]
  · simp [lower, Nat.testBit_shiftLeft]

end Silmaril.Proofs.Logic.ACL2.Standard.BitUpdate
