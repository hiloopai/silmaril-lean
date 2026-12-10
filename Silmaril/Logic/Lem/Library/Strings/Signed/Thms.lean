module

public import Silmaril.Logic.Lem.Library.Strings.Signed.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.Signed

/-! # The displayed bytes avoid parser failure and determine the integer -/

public section
namespace Silmaril.Logic.Lem.Library.Strings
open Numbers.Decimal

theorem alphabet (n : Nat) : ∀ c ∈ decimal n, Digit c :=
  Proofs.alphabet n

theorem magnitude_eq (i : Int) : magnitude (signedDecimal i) = decimal i.natAbs :=
  Proofs.magnitude_eq i

theorem signed_hol : Function.LeftInverse hol signedDecimal :=
  Proofs.signed_hol

/-- Every completion of the source's failed character match agrees. -/
theorem signed_isabelle (failure : Int) : Function.LeftInverse (isabelle failure) signedDecimal := by
  intro i
  have valid : ∀ c ∈ magnitude (signedDecimal i), Digit c := by rw [magnitude_eq]; exact alphabet _
  exact ((agrees_iff _).mpr valid failure).trans (signed_hol i)

theorem signed_injective : Function.Injective signedDecimal :=
  signed_hol.injective

end Silmaril.Logic.Lem.Library.Strings
