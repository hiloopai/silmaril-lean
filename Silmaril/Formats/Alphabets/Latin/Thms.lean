module

public import Silmaril.Formats.Alphabets.Latin.Defs
public import Silmaril.Formats.Alphabets.Core.Thms
public import Silmaril.Formats.Grammar.Alphabet.Thms

/-!
# Laws of the basic Latin alphabets

* The letter type is the caseless carrier of `Grammar.Alphabet` (`Letter.equivFin`).
  Its spellings agree with `Grammar.Alphabet.CasedLatin`, and the uppercase and
  lowercase tables list them in letter order.
* The digit tables agree with `Grammar.Alphabet.Digit`.
* The tables are contiguous code ranges where expected (`CoversCodeRange` witnesses),
  and each prefix relation is a renaming of decoders.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets.Latin

open CategoryTheory Silmaril.Formats.TextDecoder Silmaril.Formats.Grammar.Alphabet

namespace Letter

theorem upper_eq_casedLatin (l : Letter) : l.upper = l.toCaseless.upper.toChar := by
  revert l; decide +kernel

theorem lower_eq_casedLatin (l : Letter) : l.lower = l.toCaseless.lower.toChar := by
  revert l; decide +kernel

theorem ofChar?_upper (l : Letter) : ofChar? l.upper = some l := by revert l; decide +kernel

theorem ofChar?_lower (l : Letter) : ofChar? l.lower = some l := by revert l; decide +kernel

theorem upper_injective : Function.Injective upper := by
  intro a b h; simpa [ofChar?_upper] using congrArg ofChar? h

theorem card : Fintype.card Letter = 26 := by simp [Fintype.card_congr equivFin]

end Letter

theorem upper_symbols : upper.symbols = Letter.all.map Letter.upper := by decide +kernel

theorem lower_symbols : lower.symbols = Letter.all.map Letter.lower := by decide +kernel

theorem decimal_get (i : Fin 10) : decimal.get (i.cast rfl) = Digit.toChar i := by
  revert i; decide +kernel

theorem sizes : upper.size = 26 ∧ lower.size = 26 ∧ cased.size = 52 ∧ binary.size = 2 ∧
    octal.size = 8 ∧ decimal.size = 10 ∧ hexUpper.size = 16 ∧ hexLower.size = 16 ∧
    alnumUpper.size = 36 ∧ alnumLower.size = 36 ∧ alnum.size = 62 := by decide +kernel

/-! ## Code ranges -/

theorem upper_coversCodeRange : CoversCodeRange upper.toPChar.dec 0x41 0x5A :=
  upper.coversCodeRange_of_coversRange (by decide +kernel)

theorem lower_coversCodeRange : CoversCodeRange lower.toPChar.dec 0x61 0x7A :=
  lower.coversCodeRange_of_coversRange (by decide +kernel)

theorem decimal_coversCodeRange : CoversCodeRange decimal.toPChar.dec 0x30 0x39 :=
  decimal.coversCodeRange_of_coversRange (by decide +kernel)

/-- The cased letters are not one code range: `[` to `` ` `` lie between the cases. -/
theorem cased_not_coversCodeRange : ¬ CoversCodeRange cased.toPChar.dec 0x41 0x7A :=
  cased.not_coversCodeRange (c := '[') (by decide) (by decide +kernel)

theorem not_coversNul : ¬ CoversNul alnum.toPChar.dec := by
  rw [alnum.coversNul_iff]; decide +kernel

/-! ## Renamings -/

/-- `binary ⟶ octal ⟶ decimal ⟶ hexUpper ⟶ alnumUpper`, each by `Fin.castLE`. -/
def binaryToOctal : binary.toCharDecoder ⟶ octal.toCharDecoder :=
  binary.prefixHom octal (by decide +kernel)

def octalToDecimal : octal.toCharDecoder ⟶ decimal.toCharDecoder :=
  octal.prefixHom decimal (by decide +kernel)

def decimalToHexUpper : decimal.toCharDecoder ⟶ hexUpper.toCharDecoder :=
  decimal.prefixHom hexUpper (by decide +kernel)

def decimalToHexLower : decimal.toCharDecoder ⟶ hexLower.toCharDecoder :=
  decimal.prefixHom hexLower (by decide +kernel)

def hexUpperToAlnumUpper : hexUpper.toCharDecoder ⟶ alnumUpper.toCharDecoder :=
  hexUpper.prefixHom alnumUpper (by decide +kernel)

def hexLowerToAlnumLower : hexLower.toCharDecoder ⟶ alnumLower.toCharDecoder :=
  hexLower.prefixHom alnumLower (by decide +kernel)

def alnumUpperToAlnum : alnumUpper.toCharDecoder ⟶ alnum.toCharDecoder :=
  alnumUpper.prefixHom alnum (by decide +kernel)

/-- The lowercase alphanumerics are included in `alnum`, but not as a prefix. -/
def alnumLowerToAlnum : alnumLower.toCharDecoder ⟶ alnum.toCharDecoder :=
  alnumLower.sub alnum (by decide +kernel)

/-- Hex digits in the two cases share only the decimal digits: no renaming exists. -/
theorem isEmpty_hexLower_hexUpper : IsEmpty (hexLower.toCharDecoder ⟶ hexUpper.toCharDecoder) :=
  not_nonempty_iff.mp fun h => by
    have := (hexLower.nonempty_hom_iff hexUpper).mp h
    revert this; decide +kernel

end Silmaril.Formats.Alphabets.Latin
