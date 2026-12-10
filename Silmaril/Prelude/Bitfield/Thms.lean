module

public import Silmaril.Prelude.Bitfield.Defs
import Silmaril.Proofs.Prelude.Bitfield.Slice
import Silmaril.Proofs.Prelude.Bitfield.Native
import Silmaril.Proofs.Prelude.Bitfield.Layout

/-! # Bit-level specifications and field update laws -/

public section

namespace Silmaril.Bitfield.Slice

variable {w n m : Nat} (s : Slice w n)

theorem mask_bit (i : Nat) :
    s.mask.getLsbD i = decide (s.lo ≤ i ∧ i < s.lo + n) :=
  Proofs.Prelude.Bitfield.mask_bit s i

theorem write_bit (x : BitVec w) (v : BitVec n) (i : Nat) :
    (s.write x v).getLsbD i =
      if s.lo ≤ i ∧ i < s.lo + n then v.getLsbD (i - s.lo) else x.getLsbD i :=
  Proofs.Prelude.Bitfield.write_bit s x v i

@[simp] theorem read_write (x : BitVec w) (v : BitVec n) : s.read (s.write x v) = v :=
  Proofs.Prelude.Bitfield.read_write s x v

@[simp] theorem write_read (x : BitVec w) : s.write x (s.read x) = x :=
  Proofs.Prelude.Bitfield.write_read s x

theorem read_write_disjoint (t : Slice w m) (h : s.Disjoint t)
    (x : BitVec w) (v : BitVec n) : t.read (s.write x v) = t.read x :=
  Proofs.Prelude.Bitfield.read_write_disjoint s t h x v

theorem flag_write (r : Slice w 1) (x : BitVec w) (v : Bool) :
    (r.write x (BitVec.ofBool v)).getLsbD r.lo = v := by
  simp [write_bit]

end Silmaril.Bitfield.Slice

namespace Silmaril.Bitfield.Native

variable {α : Type} {w n m : Nat} [Native α w] (s : Slice w n)

theorem lowMask_eq : bits (lowMask s : α) = (BitVec.allOnes n).setWidth w :=
  Proofs.Prelude.Bitfield.lowMask_eq s

theorem mask_eq : bits (mask s : α) = s.mask :=
  Proofs.Prelude.Bitfield.mask_eq s

theorem extract_eq (x : α) : bits (extract x s) = (s.read (bits x)).setWidth w :=
  Proofs.Prelude.Bitfield.extract_eq s x

theorem replace_eq (x v : α) :
    bits (replace x s v) = s.write (bits x) ((bits v).setWidth n) :=
  Proofs.Prelude.Bitfield.replace_eq s x v

@[simp] theorem extract_replace (x v : α) : extract (replace x s v) s = band v (lowMask s) :=
  Proofs.Prelude.Bitfield.extract_replace s x v

@[simp] theorem replace_extract (x : α) : replace x s (extract x s) = x :=
  Proofs.Prelude.Bitfield.replace_extract s x

theorem extract_replace_disjoint (t : Slice w m) (h : s.Disjoint t) (x v : α) :
    extract (replace x s v) t = extract x t :=
  Proofs.Prelude.Bitfield.extract_replace_disjoint s t h x v

theorem test_eq (x : α) (i : Fin w) : test x i = (bits x).getLsbD i.val :=
  Proofs.Prelude.Bitfield.test_eq x i

/-- Preserves every bit outside the slice, including reserved bits. -/
theorem test_replace_other (x v : α) (i : Fin w)
    (h : ¬ (s.lo ≤ i.val ∧ i.val < s.lo + n)) :
    test (replace x s v) i = test x i := by
  rw [test_eq, test_eq, replace_eq, Slice.write_bit, ite_eq_right h]

theorem test_put (x : α) (i j : Fin w) (v : Bool) :
    test (put x i v) j = if i = j then v else test x j :=
  Proofs.Prelude.Bitfield.test_put x i j v

end Silmaril.Bitfield.Native

namespace Silmaril.Bitfield.Layout

variable {w : Nat} (l : Layout w)

theorem bounds (s : Span) (h : s ∈ l.spans) : 0 < s.size ∧ s.lo + s.size ≤ w :=
  (Proofs.Prelude.Bitfield.bounds l.complete s h).2

theorem disjoint (a b : Span) (ha : a ∈ l.spans) (hb : b ∈ l.spans) (hne : a ≠ b) :
    a.lo + a.size ≤ b.lo ∨ b.lo + b.size ≤ a.lo :=
  Proofs.Prelude.Bitfield.disjoint l.complete a b ha hb hne

theorem contains (i : Fin w) :
    ∃ s ∈ l.spans, s.lo ≤ i.val ∧ i.val < s.lo + s.size :=
  Proofs.Prelude.Bitfield.contains l.complete (Nat.zero_le _) i.isLt

end Silmaril.Bitfield.Layout
