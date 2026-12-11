module

public import Silmaril.Logic.Lem.Library.Word.SequenceLogic
import Silmaril.Proofs.Logic.Lem.Library.Word.Sequence

public section
namespace Silmaril.Logic.Lem.Library.Word.Proofs
open BitSeq

theorem resize_clean (l : Option Nat) (x : BitSeq) : (resize l x).clean = resize l x := by
  have ht : trim x.sign x.clean.low = x.clean.low :=
    congrArg BitSeq.low (BitSeq.clean_twice ⟨none,x.sign,x.prefixBits⟩)
  cases l with
  | none =>
    change BitSeq.mk none x.sign (trim x.sign x.clean.low) = _
    rw [ht]; rfl
  | some n =>
    simp only [resize]
    split
    next h =>
      obtain ⟨m,hm,le⟩ : ∃ m, x.len = some m ∧ m ≤ n := by
        cases e : x.len <;> simp_all [clean]
      change BitSeq.mk (some n) x.sign (trim x.sign (x.clean.low.take (n-1))) = _
      rw [List.take_of_length_le (Nat.le_trans (clean_length x hm) (Nat.sub_le_sub_right le 1)), ht]
      rfl
    next =>
      split <;> exact BitSeq.clean_twice _

theorem resize_eq_write (x : BitSeq) {n} (pos : 0 < n) :
    resize (some n) x = fromInteger (some n) (machine n x).toInt := by
  obtain ⟨hl,hv⟩ := BitSeq.resize_value x pos
  obtain ⟨hl',hv'⟩ := BitSeq.fromInteger_finite (machine n x).toInt pos
  have c := (clean_eq_iff _ _).mpr ⟨hl.trans hl'.symm,hv.trans (by rw [hv', BitVec.ofInt_toInt]; rfl)⟩
  simpa only [fromInteger,resize_clean] using c

theorem unsigned_iff {n} (x : BitVec n) : x.toInt = (x.toNat : Int) ↔ x.msb = false := by
  rw [signed_value]; cases x.msb <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, iff_false]
  have h := Nat.two_pow_pos n; omega

theorem casts_iff {m} (x : BitVec m) (n : Nat) : x.signExtend n = x.setWidth n ↔ n ≤ m ∨ x.msb = false := by
  constructor
  · intro h
    by_cases le : n ≤ m
    · exact Or.inl le
    right
    have e := congrArg (fun z : BitVec n => z.getLsbD m) h
    rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth] at e
    simpa [show m < n by omega] using e
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
    by_cases lt : i < m
    · simp [hi, lt]
    · have b : x.msb = false := h.resolve_left (by omega)
      simp [hi, lt, b, show m ≤ i by omega]

end Silmaril.Logic.Lem.Library.Word.Proofs
