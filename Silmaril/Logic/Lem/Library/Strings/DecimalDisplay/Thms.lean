module

public import Silmaril.Logic.Lem.Library.Strings.DecimalDisplay.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Decimal.Isabelle.Thms
import Silmaril.Proofs.Logic.Lem.Library.Strings.DecimalDisplay

/-! # Typed display and parser equations for all four Lem numeric conversions -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.DecimalDisplay
open Core
attribute [local irreducible] linked signed unsigned
variable (isa big : Bool)

/-- Select HOL4 or Isabelle with isa, and nat/int or natural/integer with big. -/
theorem unsigned_eq (δ : TyEnv 0) : magnitude isa δ big = decimal :=
  Proofs.unsigned_eq isa big δ

theorem signed_eq (i : Int) : signedValue isa big i = signedDecimal i :=
  Proofs.signed_eq isa big i

theorem hol4_decimal (n : Nat) : magnitude isa Fin.elim0 big n = numToDecString n := by
  rw [unsigned_eq, decimal_eq]

theorem read_unsigned (n : Nat) : Numbers.toNum (magnitude isa Fin.elim0 big n) = n := by
  rw [unsigned_eq, readDecimal]

/-- Either parser recovers the integer for every completion of the failed match. -/
theorem read_signed (failure i : Int) :
    Numbers.Decimal.hol (signedValue isa big i) = i ∧
    Numbers.Decimal.isabelle failure (signedValue isa big i) = i := by
  rw [signed_eq]
  exact ⟨signed_hol i, signed_isabelle failure i⟩

/-- The two original signed parsers recover the actual signed display under either selection. -/
theorem parse_signed (q r : Int → Int) (i : Int) :
    Numbers.Decimal.Source.Isabelle.integerOfString (signedValue isa big i) = i ∧
    Numbers.Decimal.Source.HOL4.integerOfString q r (signedValue isa big i) = i := by
  rw [signed_eq]
  exact Numbers.Decimal.Source.readSigned q r i

/-- Both linked parsers also read either of the unsigned conversions. -/
theorem parse_unsigned (q r : Int → Int) (n : Nat) :
    Numbers.Decimal.Source.Isabelle.integerOfString (magnitude isa Fin.elim0 big n) = (n : Int) ∧
    Numbers.Decimal.Source.HOL4.integerOfString q r (magnitude isa Fin.elim0 big n) = (n : Int) := by
  rw [unsigned_eq, ← show signedDecimal (n : Int) = decimal n by simp [signedDecimal]]
  exact Numbers.Decimal.Source.readSigned q r n

/-- The two links induce the same functions on the integer and byte carriers. -/
theorem agreement (δ : TyEnv 0) :
    magnitude false δ big = magnitude true δ big ∧ signedValue false big = signedValue true big :=
  ⟨(unsigned_eq false big δ).trans (unsigned_eq true big δ).symm,
    funext fun i => (signed_eq false big i).trans (signed_eq true big i).symm⟩

/-- Canonical lookup and assignment laws for observations of either actual symbol. -/
theorem unsigned_realized : (unsignedSpec big).Realized (linked isa big).val.world.frame :=
  Proofs.unsigned_realized isa big

theorem signed_realized : (signedSpec big).Realized (linked isa big).val.world.frame :=
  Proofs.signed_realized isa big

end Silmaril.Logic.Lem.Library.Strings.DecimalDisplay
