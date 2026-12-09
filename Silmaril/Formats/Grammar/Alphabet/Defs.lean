module

public import Silmaril.Formats.Ascii.Checked.Defs

/-!
# Checked ASCII alphabets

Byte tests and Unicode character tests lift a class on checked ASCII characters.
Unicode inputs are scalar values, and bytes are tested individually. The byte
interface can be used by a prefix parser or a regex character class.

A decimal digit is its numeric value. A caseless Latin letter is its index in
the 26-letter ASCII alphabet. A cased letter pairs the index with its case.
Folding forgets this case, and spelling a caseless letter chooses a case.
-/

@[expose] public section
namespace Silmaril.Formats.Grammar.Alphabet

abbrev AsciiChar := Ascii.Checked.Char

/-- An executable class on checked ASCII characters. -/
abbrev AsciiClass := AsciiChar → Bool

namespace AsciiClass

/-- A checked character satisfying the class. -/
abbrev Member (cls : AsciiClass) := {c : AsciiChar // cls c = true}

def ofAscii? (cls : AsciiClass) (c : AsciiChar) : Option cls.Member :=
  if h : cls c = true then some ⟨c, h⟩ else none

def ofChar? (cls : AsciiClass) (c : Char) : Option cls.Member :=
  (Ascii.Checked.Char.ofChar? c).bind cls.ofAscii?

def ofByte? (cls : AsciiClass) (b : UInt8) : Option cls.Member :=
  (Ascii.Checked.Char.ofByte? b).bind cls.ofAscii?

def testChar (cls : AsciiClass) (c : Char) : Bool := (cls.ofChar? c).isSome

def testByte (cls : AsciiClass) (b : UInt8) : Bool := (cls.ofByte? b).isSome

end AsciiClass

inductive LetterCase where
  | lower
  | upper
  deriving DecidableEq, Repr

/-- The ASCII letters, optionally restricted to one case. -/
def latin (letterCase : Option LetterCase := none) : AsciiClass :=
  match letterCase with
  | none => Silmaril.Ascii.isAlpha ∘ Ascii.Checked.Char.toChar
  | some .lower => Silmaril.Ascii.isLower ∘ Ascii.Checked.Char.toChar
  | some .upper => Silmaril.Ascii.isUpper ∘ Ascii.Checked.Char.toChar

/-- The ASCII decimal digits. -/
def digit : AsciiClass := Silmaril.Ascii.isDigit ∘ Ascii.Checked.Char.toChar

/-- ASCII letters and digits, with an optional restriction on the letters. -/
def alnum (letterCase : Option LetterCase := none) : AsciiClass :=
  fun c => latin letterCase c || digit c

/-- Single-character start class of the ASCII C identifier profile, using
letters and underscore (WG14 N1570 §6.4.2.1). A case restriction selects a
subclass of that profile. -/
def cIdentifierStart (letterCase : Option LetterCase := none) : AsciiClass :=
  fun c => latin letterCase c || c.toChar == '_'

/-- Single-character continuation class of the ASCII C identifier profile.
With digits disabled this is the start class. -/
def cIdentifierContinue (letterCase : Option LetterCase := none)
    (allowDigits : Bool := true) : AsciiClass :=
  fun c => cIdentifierStart letterCase c || (allowDigits && digit c)

/-- The values of the ten decimal digits, with `0` spelled `'0'`. -/
abbrev Digit := Fin 10

namespace Digit

def toAscii (d : Digit) : AsciiChar :=
  ⟨Char.ofNat (0x30 + d.val), by
    rw [Silmaril.Ascii.toNat_ofNat_of_lt (by have := d.isLt; omega)]
    have := d.isLt
    omega⟩

def toChar (d : Digit) : Char := d.toAscii.toChar

def ofAscii? (c : AsciiChar) : Option Digit :=
  if h : digit c = true then
    some ⟨c.toChar.toNat - 0x30, by
      simp only [digit, Function.comp_apply, Silmaril.Ascii.isDigit,
        Bool.and_eq_true, decide_eq_true_eq] at h
      omega⟩
  else none

def ofChar? (c : Char) : Option Digit := (Ascii.Checked.Char.ofChar? c).bind ofAscii?

def ofByte? (b : UInt8) : Option Digit := (Ascii.Checked.Char.ofByte? b).bind ofAscii?

end Digit

/-- The 26 Latin letter indices in ASCII, with index zero shared by `A` and `a`. -/
abbrev CaselessLatin := Fin 26

/-- A case-sensitive ASCII Latin letter, represented by its index and case. -/
structure CasedLatin where
  index : CaselessLatin
  letterCase : LetterCase
  deriving DecidableEq, Repr

namespace CaselessLatin

def lower (l : CaselessLatin) : CasedLatin := ⟨l, .lower⟩

def upper (l : CaselessLatin) : CasedLatin := ⟨l, .upper⟩

end CaselessLatin

namespace CasedLatin

/-- Forget the spelling case. Each of `CaselessLatin.lower` and
`CaselessLatin.upper` chooses a spelling. -/
def fold (l : CasedLatin) : CaselessLatin := l.index

def toAscii (l : CasedLatin) : AsciiChar :=
  let base := match l.letterCase with
    | .lower => 0x61
    | .upper => 0x41
  ⟨Char.ofNat (base + l.index.val), by
    have := l.index.isLt
    have hb : base ≤ 0x61 := by cases h : l.letterCase <;> simp [base, h]
    rw [Silmaril.Ascii.toNat_ofNat_of_lt (by omega)]
    omega⟩

def toChar (l : CasedLatin) : Char := l.toAscii.toChar

def ofAscii? (c : AsciiChar) : Option CasedLatin :=
  if h : latin (some .lower) c = true then
    some ⟨⟨c.toChar.toNat - 0x61, by
      simp only [latin, Function.comp_apply, Silmaril.Ascii.isLower,
        Bool.and_eq_true, decide_eq_true_eq] at h
      omega⟩, .lower⟩
  else if h : latin (some .upper) c = true then
    some ⟨⟨c.toChar.toNat - 0x41, by
      simp only [latin, Function.comp_apply, Silmaril.Ascii.isUpper,
        Bool.and_eq_true, decide_eq_true_eq] at h
      omega⟩, .upper⟩
  else none

def ofChar? (c : Char) : Option CasedLatin := (Ascii.Checked.Char.ofChar? c).bind ofAscii?

def ofByte? (b : UInt8) : Option CasedLatin := (Ascii.Checked.Char.ofByte? b).bind ofAscii?

end CasedLatin

end Silmaril.Formats.Grammar.Alphabet
end
