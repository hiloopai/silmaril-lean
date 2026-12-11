module

public import Silmaril.Prelude.Bitfield.Defs
import Silmaril.Proofs.Prelude.Bitfield.Slice

public section

namespace Silmaril.Proofs.Prelude.Bitfield

open Silmaril.Bitfield Silmaril.Bitfield.Native
variable {α : Type} {w n m : Nat} [Native α w] (s : Slice w n)

theorem lowMask_eq : bits (lowMask s : α) = (BitVec.allOnes n).setWidth w := by
  have := s.fits
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lowMask, bits_shr, bits_not, bits_word, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  grind

theorem mask_eq : bits (mask s : α) = s.mask := by
  simp [mask, start, Slice.mask, lowMask_eq]

theorem extract_eq (x : α) : bits (extract x s) = (s.read (bits x)).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [extract, start, lowMask_eq, Slice.read, bits_and, bits_shr,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  exact Bool.and_comm _ _

theorem replace_eq (x v : α) :
    bits (replace x s v) = s.write (bits x) ((bits v).setWidth n) := by
  simp only [replace, bits_or, bits_and, bits_not, bits_shl, mask_eq,
    Slice.write, start, lowMask_eq]
  congr 2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.true_and]
  exact Bool.and_comm _ _

private theorem inj {x y : α} (h : bits x = bits y) : x = y := by
  simpa using congrArg (word (α := α)) h

theorem extract_replace (x v : α) : extract (replace x s v) s = band v (lowMask s) := by
  apply inj
  rw [extract_eq, replace_eq, read_write, bits_and, lowMask_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.true_and]
  exact Bool.and_comm _ _

theorem replace_extract (x : α) : replace x s (extract x s) = x := by
  apply inj
  rw [replace_eq, extract_eq]
  have h : n ≤ w := by have := s.fits; omega
  simp [h, write_read]

theorem extract_replace_disjoint (t : Slice w m) (h : s.Disjoint t) (x v : α) :
    extract (replace x s v) t = extract x t := by
  apply inj
  rw [extract_eq, replace_eq, read_write_disjoint s t h, extract_eq]

theorem test_eq (x : α) (i : Fin w) : test x i = (bits x).getLsbD i.val := by
  simp [test]

theorem test_put (x : α) (i j : Fin w) (v : Bool) :
    test (put x i v) j = if i = j then v else test x j := by
  rw [test_eq, put, replace_eq, write_bit, bits_word, test_eq]
  by_cases h : i = j
  · subst j
    have : 0 < w := by have := i.isLt; omega
    simp [this]
  · simp [h, show ¬ (i.val ≤ j.val ∧ j.val < i.val + 1) by omega]

end Silmaril.Proofs.Prelude.Bitfield
