module

public import Silmaril.Logic.Lem.Library.Strings.Signed.Defs

namespace Silmaril.Logic.Lem.Library.Strings.Proofs
open Numbers.Decimal

private theorem push_digit (n : Nat) : Digit (digit n) := by
  change 48 ≤ (n % 10 + 48) % 256 ∧ (n % 10 + 48) % 256 ≤ 57
  omega

private theorem all_digits (n : Nat) (s : List UInt8) (h : ∀ c ∈ s, Digit c) :
    ∀ c ∈ digits n s, Digit c := by
  rw [digits]
  split
  · exact h
  · exact all_digits (n / 10) _ (List.forall_mem_cons.mpr ⟨push_digit n, h⟩)
termination_by n

public theorem alphabet (n : Nat) : ∀ c ∈ decimal n, Digit c := by
  unfold decimal
  split
  · simp [Digit]
  · exact all_digits n [] (by simp)

private theorem unsigned (n : Nat) : (decimal n).head? ≠ some 45 := by
  intro h
  have d := alphabet n 45 (List.mem_of_head? h)
  exact (show ¬ Digit 45 by decide) d

public theorem magnitude_eq (i : Int) : magnitude (signedDecimal i) = decimal i.natAbs := by
  unfold signedDecimal
  split <;> simp [magnitude, unsigned]

public theorem signed_hol (i : Int) : hol (signedDecimal i) = i := by
  rw [hol, magnitude_eq, Strings.readDecimal]
  unfold signed signedDecimal
  split <;> simp only [List.head?_cons, unsigned, ↓reduceIte] <;> omega

end Silmaril.Logic.Lem.Library.Strings.Proofs
