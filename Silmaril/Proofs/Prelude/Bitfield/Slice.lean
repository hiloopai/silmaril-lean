module

public import Silmaril.Prelude.Bitfield.Defs

public section

namespace Silmaril.Proofs.Prelude.Bitfield

open Silmaril.Bitfield
variable {w n m : Nat} (s : Slice w n)

theorem mask_bit (i : Nat) :
    s.mask.getLsbD i = decide (s.lo ≤ i ∧ i < s.lo + n) := by
  have := s.fits
  simp only [Slice.mask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes]
  grind

theorem write_bit (x : BitVec w) (v : BitVec n) (i : Nat) :
    (s.write x v).getLsbD i =
      if s.lo ≤ i ∧ i < s.lo + n then v.getLsbD (i - s.lo) else x.getLsbD i := by
  have := s.fits
  simp only [Slice.write, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    mask_bit, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  grind

theorem read_write (x : BitVec w) (v : BitVec n) : s.read (s.write x v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Slice.read, hi, write_bit]

theorem write_read (x : BitVec w) : s.write x (s.read x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [write_bit]
  split
  · simp [Slice.read, show i - s.lo < n by omega, show s.lo + (i - s.lo) = i by omega]
  · rfl

theorem read_write_disjoint (t : Slice w m) (h : s.Disjoint t)
    (x : BitVec w) (v : BitVec n) : t.read (s.write x v) = t.read x := by
  unfold Slice.Disjoint at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Slice.read, hi, write_bit, show ¬ (s.lo ≤ t.lo + i ∧ t.lo + i < s.lo + n) by omega]

end Silmaril.Proofs.Prelude.Bitfield
