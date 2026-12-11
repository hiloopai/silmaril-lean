module

public import Silmaril.Logic.Lem.Library.Numbers.Decimal.Defs

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Proofs
open Decimal

private theorem append_digit (c : UInt8) (xs : List UInt8) :
    (toNum (c :: xs).reverse : Int) =
      ((unhex c % 10 : Nat) : Int) + 10 * (toNum xs.reverse : Int) := by
  simp only [toNum, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Int.natCast_add, Int.natCast_mul]
  rfl

theorem digit_value (z : Int) {c : UInt8} (h : Digit c) :
    ofChar z c = ((unhex c % 10 : Nat) : Int) := by
  simp only [ofChar, unhex, ite_eq_left h]
  unfold Digit at h
  omega

theorem helper_digits (z : Int) {xs : List UInt8} (h : ∀ c ∈ xs, Digit c) :
    helper z xs = (toNum xs.reverse : Int) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    change ofChar z c + 10 * helper z xs = _
    rw [append_digit, digit_value z (h c (.head _)), ih (fun d hd => h d (.tail _ hd))]

theorem helper_mono (a b : Int) (h : a < b) (xs : List UInt8) :
    helper a xs ≤ helper b xs ∧ (helper a xs = helper b xs ↔ ∀ c ∈ xs, Digit c) := by
  induction xs with
  | nil => simp [helper]
  | cons c xs ih =>
    simp only [List.forall_mem_cons, ← ih.2]
    change ofChar a c + 10 * helper a xs ≤ ofChar b c + 10 * helper b xs ∧
      (ofChar a c + 10 * helper a xs = ofChar b c + 10 * helper b xs ↔ Digit c ∧ _)
    by_cases hd : Digit c
    · rw [ofChar, ofChar, ite_eq_left hd, ite_eq_left hd]; omega
    · rw [ofChar, ofChar, ite_eq_right hd, ite_eq_right hd]; omega

/-- Outside the digit range all discrepancies have the same sign. Inside
the range equality forces equality of the units digits modulo ten. -/
theorem helper_agrees (z : Int) (xs : List UInt8) :
    (z < 0 → helper z xs ≤ (toNum xs.reverse : Int)) ∧
    (9 < z → (toNum xs.reverse : Int) ≤ helper z xs) ∧
    (helper z xs = (toNum xs.reverse : Int) ↔
      ∀ c ∈ xs, Digit c ∨ ((unhex c % 10 : Nat) : Int) = z) := by
  induction xs with
  | nil => simp [helper, toNum]
  | cons c xs ih =>
    simp only [List.forall_mem_cons, ← ih.2.2]
    rw [append_digit, show helper z (c :: xs) = ofChar z c + 10 * helper z xs from rfl]
    by_cases hd : Digit c
    · rw [digit_value _ hd]; omega
    · rw [ofChar, ite_eq_right hd]; omega

theorem signed_inj (s : List UInt8) (x y : Int) : signed s x = signed s y ↔ x = y := by
  unfold signed
  split <;> simp

theorem decimal_iff (s : List UInt8) :
    (∀ z, Decimal.isabelle z s = Decimal.hol s) ↔ ∀ c ∈ magnitude s, Digit c := by
  constructor
  · intro h
    have eq := (signed_inj s _ _).mp ((h 0).trans (h 1).symm)
    simpa only [List.mem_reverse] using (helper_mono 0 1 (by decide) _).2.mp eq
  · intro h z
    unfold Decimal.isabelle Decimal.hol
    rw [helper_digits z (by simpa only [List.mem_reverse] using h), List.reverse_reverse]

theorem fixed_iff (z : Int) (s : List UInt8) :
    Decimal.isabelle z s = Decimal.hol s ↔ ∀ c ∈ magnitude s, Digit c ∨ ((unhex c % 10 : Nat) : Int) = z := by
  unfold Decimal.isabelle Decimal.hol
  rw [signed_inj]
  simpa only [List.reverse_reverse, List.mem_reverse] using (helper_agrees z (magnitude s).reverse).2.2

theorem possible_iff (s : List UInt8) :
    (∃ z, Decimal.isabelle z s = Decimal.hol s) ↔ ∀ a ∈ magnitude s, ∀ b ∈ magnitude s,
      ¬ Digit a → ¬ Digit b → unhex a % 10 = unhex b % 10 := by
  constructor
  · rintro ⟨z, h⟩ a ha b hb na nb
    have hf := (fixed_iff z s).mp h
    exact Int.ofNat.inj (((hf a ha).resolve_left na).trans ((hf b hb).resolve_left nb).symm)
  · intro h
    by_cases hd : ∀ c ∈ magnitude s, Digit c
    · exact ⟨0, (decimal_iff s).mpr hd 0⟩
    · simp only [Classical.not_forall] at hd
      obtain ⟨c, hc, hn⟩ := hd
      refine ⟨(unhex c % 10 : Nat), (fixed_iff _ s).mpr fun a ha => ?_⟩
      by_cases valid : Digit a
      · exact .inl valid
      · exact .inr (congrArg Int.ofNat (h a ha c hc valid hn))

end Silmaril.Logic.Lem.Library.Numbers.Proofs
