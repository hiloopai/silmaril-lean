module

public import Silmaril.Logic.Lem.Library.Numbers.Decimal.Defs
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Decimal

/-! # Decimal input is exactly the domain of agreement independent of failwith -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Decimal

theorem helper_digits (z : Int) {xs : List UInt8} (h : ∀ c ∈ xs, Digit c) :
    helper z xs = (toNum xs.reverse : Int) :=
  Proofs.helper_digits z h

/-- Even one non-digit changes the result when the shared failure value
changes. A leading minus reverses the order but preserves injectivity. -/
theorem failure_independent_iff (s : List UInt8) {a b : Int} (h : a < b) :
    isabelle a s = isabelle b s ↔ ∀ c ∈ magnitude s, Digit c := by
  unfold isabelle
  rw [Proofs.signed_inj, (Proofs.helper_mono a b h _).2]
  simp only [List.mem_reverse]

/-- Empty input and the solitary minus sign both have magnitude zero. -/
theorem agrees_iff (s : List UInt8) :
    (∀ z, isabelle z s = hol s) ↔ ∀ c ∈ magnitude s, Digit c :=
  Proofs.decimal_iff s

/-- The scalar interpretation uses the integer point at a failed match.
Some malformed strings agree accidentally, for example "a" and "?". -/
theorem scalar_iff (s : List UInt8) :
    isabelle 0 s = hol s ↔ ∀ c ∈ magnitude s, Digit c ∨ unhex c % 10 = 0 := by
  unfold isabelle hol
  rw [Proofs.signed_inj]
  simpa only [List.reverse_reverse, List.mem_reverse] using (Proofs.helper_zero (magnitude s).reverse).2

end Silmaril.Logic.Lem.Library.Numbers.Decimal
