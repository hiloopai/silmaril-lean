module

public import Silmaril.Logic.Lem.Library.Numbers.Decimal.Isabelle.Defs
public import Silmaril.Logic.Lem.Library.Strings.Signed.Thms
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Decimal.Isabelle

/-! # The interpreted Num_extra exports on all byte strings -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Decimal.Source.Isabelle

theorem digit_eq (b : UInt8) : integerOfChar b = ofChar 0 b :=
  Proofs.digit_eq b

theorem helper_eq (xs : List UInt8) : integerOfStringHelper xs = helper 0 xs :=
  Proofs.helper_eq xs

theorem helper_cons (b : UInt8) (bs : List UInt8) :
    integerOfStringHelper (b :: bs) = integerOfChar b + 10 * integerOfStringHelper bs := by
  rw [digit_eq, helper_eq, helper_eq]
  rfl

/-- The scalar interpretation of failwith at Num.integer returns zero. -/
theorem equation (s : List UInt8) : integerOfString s = Decimal.isabelle 0 s :=
  Proofs.equation s

/-- Exact agreement of the two original signed parsers. -/
theorem agrees_iff (q r : Int → Int) (s : List UInt8) :
    integerOfString s = HOL4.integerOfString q r s ↔
      ∀ b ∈ magnitude s, Digit b ∨ unhex b % 10 = 0 := by
  rw [equation, HOL4.equation]
  exact scalar_iff s

theorem malformed (q r : Int → Int) :
    integerOfString "f?A1".toUTF8.data.toList = 1 ∧
    HOL4.integerOfString q r "f?A1".toUTF8.data.toList = 5001 := by
  rw [equation, HOL4.equation]
  decide +kernel

example : integerOfString "-4096".toUTF8.data.toList = -4096 := by
  rw [equation]; decide +kernel

/-- The exported digit, recursion and signed parser each retain their
equation through every later linker extension. -/
theorem char_realized : charOp.Realized imported.development.world.frame :=
  (Op.realized_iff charRef char_key).mpr (funext digit_eq)

theorem helper_realized : helperOp.Realized imported.development.world.frame :=
  (Op.realized_iff helperRef helper_key).mpr (funext helper_eq)

theorem signed_realized : signedOp.Realized imported.development.world.frame :=
  (Op.realized_iff ref signed_key).mpr (funext equation)

end Silmaril.Logic.Lem.Library.Numbers.Decimal.Source.Isabelle

namespace Silmaril.Logic.Lem.Library.Numbers.Decimal.Source

/-- Both imported parsers recover every integer from the byte string
given by the signed display equation in String_extra. -/
theorem readSigned (q r : Int → Int) (i : Int) :
    Isabelle.integerOfString (Strings.signedDecimal i) = i ∧
      HOL4.integerOfString q r (Strings.signedDecimal i) = i := by
  rw [Isabelle.equation, HOL4.equation]
  exact ⟨Strings.signed_isabelle 0 i, Strings.signed_hol i⟩

end Silmaril.Logic.Lem.Library.Numbers.Decimal.Source
