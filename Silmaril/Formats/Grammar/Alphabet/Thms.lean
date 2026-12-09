module

public import Silmaril.Formats.Grammar.Alphabet.Defs
import Silmaril.Proofs.Formats.Grammar.Alphabet.Basic

/-! Exact conversions, character-class reflection and the laws of case folding. -/

@[expose] public section
namespace Silmaril.Formats.Grammar.Alphabet

namespace AsciiClass

theorem ofAscii?_eq_some_iff {cls : AsciiClass} {c : AsciiChar} {a : cls.Member} :
    cls.ofAscii? c = some a ↔ a.val = c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.AsciiClass.ofAscii?_eq_some_iff

theorem ofChar?_eq_some_iff {cls : AsciiClass} {c : Char} {a : cls.Member} :
    cls.ofChar? c = some a ↔ a.val.toChar = c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.AsciiClass.ofChar?_eq_some_iff

theorem ofByte?_eq_some_iff {cls : AsciiClass} {b : UInt8} {a : cls.Member} :
    cls.ofByte? b = some a ↔ a.val.toByte = b :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.AsciiClass.ofByte?_eq_some_iff

/-- The Unicode test recognizes exactly the image of the checked class. -/
theorem testChar_iff (cls : AsciiClass) (c : Char) :
    cls.testChar c = true ↔ ∃ a : cls.Member, a.val.toChar = c := by
  simp only [testChar, Option.isSome_iff_exists, ofChar?_eq_some_iff]

/-- The byte test recognizes exactly the bytes of the checked class. -/
theorem testByte_iff (cls : AsciiClass) (b : UInt8) :
    cls.testByte b = true ↔ ∃ a : cls.Member, a.val.toByte = b := by
  simp only [testByte, Option.isSome_iff_exists, ofByte?_eq_some_iff]

@[simp] theorem testChar_toChar (cls : AsciiClass) (c : AsciiChar) :
    cls.testChar c.toChar = cls c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.AsciiClass.testChar_toChar cls c

@[simp] theorem testByte_toByte (cls : AsciiClass) (c : AsciiChar) :
    cls.testByte c.toByte = cls c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.AsciiClass.testByte_toByte cls c

end AsciiClass

namespace Digit

theorem toNat_toChar (d : Digit) : d.toChar.toNat = 0x30 + d.val :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.Digit.toNat_toChar d

theorem ofAscii?_eq_some_iff {c : AsciiChar} {d : Digit} :
    Digit.ofAscii? c = some d ↔ d.toAscii = c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.Digit.ofAscii?_eq_some_iff

theorem ofChar?_eq_some_iff {c : Char} {d : Digit} :
    Digit.ofChar? c = some d ↔ d.toChar = c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.Digit.ofChar?_eq_some_iff

theorem ofByte?_eq_some_iff {b : UInt8} {d : Digit} :
    Digit.ofByte? b = some d ↔ d.toAscii.toByte = b :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.Digit.ofByte?_eq_some_iff

theorem toChar_injective : Function.Injective Digit.toChar := by
  intro a b h
  exact Option.some.inj ((ofChar?_eq_some_iff.mpr rfl).symm.trans
    (ofChar?_eq_some_iff.mpr h.symm))

theorem toAscii_injective : Function.Injective Digit.toAscii :=
  fun _ _ h => toChar_injective (congrArg Ascii.Checked.Char.toChar h)

end Digit

namespace CasedLatin

/-- Choosing the lowercase spelling is a section of folding. -/
@[simp] theorem fold_lower (l : CaselessLatin) : fold l.lower = l := rfl

/-- Choosing the uppercase spelling is a section of folding. -/
@[simp] theorem fold_upper (l : CaselessLatin) : fold l.upper = l := rfl

theorem fold_not_injective : ¬ Function.Injective fold := by
  intro h
  exact (by decide : (0 : CaselessLatin).lower ≠ (0 : CaselessLatin).upper)
    (h (show fold (0 : CaselessLatin).lower = fold (0 : CaselessLatin).upper from rfl))

theorem toNat_toChar (l : CasedLatin) :
    l.toChar.toNat = (match l.letterCase with | .lower => 0x61 | .upper => 0x41) +
      l.index.val :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.CasedLatin.toNat_toChar l

theorem ofAscii?_eq_some_iff {c : AsciiChar} {l : CasedLatin} :
    CasedLatin.ofAscii? c = some l ↔ l.toAscii = c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.CasedLatin.ofAscii?_eq_some_iff

theorem ofChar?_eq_some_iff {c : Char} {l : CasedLatin} :
    CasedLatin.ofChar? c = some l ↔ l.toChar = c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.CasedLatin.ofChar?_eq_some_iff

theorem ofByte?_eq_some_iff {b : UInt8} {l : CasedLatin} :
    CasedLatin.ofByte? b = some l ↔ l.toAscii.toByte = b :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.CasedLatin.ofByte?_eq_some_iff

theorem toChar_injective : Function.Injective CasedLatin.toChar := by
  intro a b h
  exact Option.some.inj ((ofChar?_eq_some_iff.mpr rfl).symm.trans
    (ofChar?_eq_some_iff.mpr h.symm))

theorem toAscii_injective : Function.Injective CasedLatin.toAscii :=
  fun _ _ h => toChar_injective (congrArg Ascii.Checked.Char.toChar h)

end CasedLatin

theorem digit_iff (c : AsciiChar) : digit c = true ↔ ∃ d : Digit, d.toAscii = c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.Digit.digit_iff c

theorem latin_iff (c : AsciiChar) :
    latin none c = true ↔ ∃ l : CasedLatin, l.toAscii = c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.CasedLatin.latin_iff c

theorem latin_lower_iff (c : AsciiChar) :
    latin (some .lower) c = true ↔ ∃ l : CaselessLatin, l.lower.toAscii = c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.CasedLatin.latin_lower_iff c

theorem latin_upper_iff (c : AsciiChar) :
    latin (some .upper) c = true ↔ ∃ l : CaselessLatin, l.upper.toAscii = c :=
  Silmaril.Proofs.Formats.Grammar.Alphabet.CasedLatin.latin_upper_iff c

theorem cIdentifierContinue_noDigits (letterCase : Option LetterCase) :
    cIdentifierContinue letterCase false = cIdentifierStart letterCase := by
  funext c
  simp [cIdentifierContinue]

theorem cIdentifierContinue_of_start {letterCase : Option LetterCase} {allowDigits : Bool}
    {c : AsciiChar} (h : cIdentifierStart letterCase c = true) :
    cIdentifierContinue letterCase allowDigits c = true := by
  simp [cIdentifierContinue, h]

end Silmaril.Formats.Grammar.Alphabet
end
