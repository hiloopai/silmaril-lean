module

public import Silmaril.Formats.Grammar.Alphabet.Defs
import Silmaril.Formats.Ascii.Checked.Thms

public section
namespace Silmaril.Proofs.Formats.Grammar.Alphabet

open Silmaril.Formats.Grammar.Alphabet
open Silmaril.Formats

private theorem ascii_eq_iff {a b : AsciiChar} :
    a = b ↔ a.toChar.toNat = b.toChar.toNat := by
  cases a
  cases b
  simp [Ascii.Checked.Char.toChar, _root_.Char.toNat_inj]

private theorem bind_ofChar?_eq_some_iff {α : Type} {parse : AsciiChar → Option α}
    {toAscii : α → AsciiChar}
    (exactParse : ∀ c a, parse c = some a ↔ toAscii a = c)
    {c : _root_.Char} {a : α} :
    (Ascii.Checked.Char.ofChar? c).bind parse = some a ↔ (toAscii a).toChar = c := by
  simp only [Option.bind_eq_some_iff, Ascii.Checked.Char.ofChar?_eq_some_iff, exactParse]
  constructor
  · rintro ⟨_, hc, rfl⟩
    exact hc
  · intro h
    exact ⟨toAscii a, h, rfl⟩

private theorem bind_ofByte?_eq_some_iff {α : Type} {parse : AsciiChar → Option α}
    {toAscii : α → AsciiChar}
    (exactParse : ∀ c a, parse c = some a ↔ toAscii a = c)
    {b : UInt8} {a : α} :
    (Ascii.Checked.Char.ofByte? b).bind parse = some a ↔ (toAscii a).toByte = b := by
  simp only [Option.bind_eq_some_iff, Ascii.Checked.Char.ofByte?_eq_some_iff, exactParse]
  constructor
  · rintro ⟨_, hb, rfl⟩
    exact hb
  · intro h
    exact ⟨toAscii a, h, rfl⟩

namespace AsciiClass

theorem ofAscii?_eq_some_iff {cls : AsciiClass} {c : AsciiChar} {a : cls.Member} :
    cls.ofAscii? c = some a ↔ a.val = c := by
  constructor
  · unfold AsciiClass.ofAscii?
    split
    · exact fun h => congrArg Subtype.val (Option.some.inj h).symm
    · simp
  · rintro rfl
    simp [AsciiClass.ofAscii?, a.property]

theorem ofChar?_eq_some_iff {cls : AsciiClass} {c : _root_.Char} {a : cls.Member} :
    cls.ofChar? c = some a ↔ a.val.toChar = c :=
  bind_ofChar?_eq_some_iff fun _ _ => ofAscii?_eq_some_iff

theorem ofByte?_eq_some_iff {cls : AsciiClass} {b : UInt8} {a : cls.Member} :
    cls.ofByte? b = some a ↔ a.val.toByte = b :=
  bind_ofByte?_eq_some_iff fun _ _ => ofAscii?_eq_some_iff

theorem testChar_toChar (cls : AsciiClass) (c : AsciiChar) :
    cls.testChar c.toChar = cls c := by
  rw [AsciiClass.testChar, AsciiClass.ofChar?, Ascii.Checked.Char.toChar_value,
    Ascii.Checked.Char.ofChar?_toChar]
  change (cls.ofAscii? c).isSome = cls c
  unfold AsciiClass.ofAscii?
  split <;> simp_all

theorem testByte_toByte (cls : AsciiClass) (c : AsciiChar) :
    cls.testByte c.toByte = cls c := by
  rw [AsciiClass.testByte, AsciiClass.ofByte?, Ascii.Checked.Char.ofByte?_toByte]
  change (cls.ofAscii? c).isSome = cls c
  unfold AsciiClass.ofAscii?
  split <;> simp_all

end AsciiClass

namespace Digit

theorem toNat_toChar (d : Digit) : d.toChar.toNat = 0x30 + d.val := by
  have := d.isLt
  exact Silmaril.Ascii.toNat_ofNat_of_lt (by omega)

theorem ofAscii?_eq_some_iff {c : AsciiChar} {d : Digit} :
    Digit.ofAscii? c = some d ↔ d.toAscii = c := by
  rw [ascii_eq_iff]
  change _ ↔ d.toChar.toNat = c.toChar.toNat
  rw [toNat_toChar]
  have := d.isLt
  unfold Digit.ofAscii?
  split
  · rename_i h
    have hr : 0x30 ≤ c.toChar.toNat ∧ c.toChar.toNat ≤ 0x39 := by
      simpa only [digit, Function.comp_apply, Silmaril.Ascii.isDigit, Bool.and_eq_true,
        decide_eq_true_eq] using h
    simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp_all only [digit, Function.comp_apply, Silmaril.Ascii.isDigit, Bool.and_eq_true,
      decide_eq_true_eq, reduceCtorEq, false_iff]
    omega

theorem ofChar?_eq_some_iff {c : _root_.Char} {d : Digit} :
    Digit.ofChar? c = some d ↔ d.toChar = c :=
  bind_ofChar?_eq_some_iff fun _ _ => ofAscii?_eq_some_iff

theorem ofByte?_eq_some_iff {b : UInt8} {d : Digit} :
    Digit.ofByte? b = some d ↔ d.toAscii.toByte = b :=
  bind_ofByte?_eq_some_iff fun _ _ => ofAscii?_eq_some_iff

theorem digit_iff (c : AsciiChar) : digit c = true ↔ ∃ d : Digit, d.toAscii = c := by
  simp only [← ofAscii?_eq_some_iff, ← Option.isSome_iff_exists, Digit.ofAscii?]
  split <;> simp_all

end Digit

namespace CasedLatin

theorem toNat_toChar (l : CasedLatin) :
    l.toChar.toNat = (match l.letterCase with | .lower => 0x61 | .upper => 0x41) +
      l.index.val := by
  cases l with
  | mk index letterCase =>
    have := index.isLt
    cases letterCase
    · exact Silmaril.Ascii.toNat_ofNat_of_lt (show 0x61 + index.val < 0xD800 by omega)
    · exact Silmaril.Ascii.toNat_ofNat_of_lt (show 0x41 + index.val < 0xD800 by omega)

private theorem lower_range (c : AsciiChar) :
    latin (some .lower) c = true ↔ 0x61 ≤ c.toChar.toNat ∧ c.toChar.toNat ≤ 0x7A := by
  simp only [latin, Function.comp_apply, Silmaril.Ascii.isLower, Bool.and_eq_true,
    decide_eq_true_eq]

private theorem upper_range (c : AsciiChar) :
    latin (some .upper) c = true ↔ 0x41 ≤ c.toChar.toNat ∧ c.toChar.toNat ≤ 0x5A := by
  simp only [latin, Function.comp_apply, Silmaril.Ascii.isUpper, Bool.and_eq_true,
    decide_eq_true_eq]

theorem ofAscii?_eq_some_iff {c : AsciiChar} {l : CasedLatin} :
    CasedLatin.ofAscii? c = some l ↔ l.toAscii = c := by
  rw [ascii_eq_iff]
  change _ ↔ l.toChar.toNat = c.toChar.toNat
  rw [toNat_toChar]
  obtain ⟨index, letterCase⟩ := l
  have := index.isLt
  unfold CasedLatin.ofAscii?
  split
  · rename_i hl
    have hr := (lower_range c).mp hl
    cases letterCase <;>
      simp only [Option.some.injEq, CasedLatin.mk.injEq, Fin.ext_iff,
        reduceCtorEq, and_true, and_false, false_iff] <;> dsimp at * <;> omega
  · rename_i hl
    have hrl := mt (lower_range c).mpr hl
    split
    · rename_i hu
      have hr := (upper_range c).mp hu
      cases letterCase <;>
        simp only [Option.some.injEq, CasedLatin.mk.injEq, Fin.ext_iff,
          reduceCtorEq, and_true, and_false, false_iff] <;> dsimp at * <;> omega
    · rename_i hu
      have hru := mt (upper_range c).mpr hu
      cases letterCase <;> simp only [reduceCtorEq, false_iff] <;> dsimp at * <;> omega

theorem ofChar?_eq_some_iff {c : _root_.Char} {l : CasedLatin} :
    CasedLatin.ofChar? c = some l ↔ l.toChar = c :=
  bind_ofChar?_eq_some_iff fun _ _ => ofAscii?_eq_some_iff

theorem ofByte?_eq_some_iff {b : UInt8} {l : CasedLatin} :
    CasedLatin.ofByte? b = some l ↔ l.toAscii.toByte = b :=
  bind_ofByte?_eq_some_iff fun _ _ => ofAscii?_eq_some_iff

theorem latin_iff (c : AsciiChar) :
    latin none c = true ↔ ∃ l : CasedLatin, l.toAscii = c := by
  change (latin (some .upper) c || latin (some .lower) c) = true ↔ _
  simp only [← ofAscii?_eq_some_iff, ← Option.isSome_iff_exists, CasedLatin.ofAscii?]
  split
  · simp_all
  · split <;> simp_all

private theorem exists_letterIndex_iff {base n : Nat} :
    (∃ l : CaselessLatin, base + l.val = n) ↔ base ≤ n ∧ n ≤ base + 25 := by
  constructor
  · rintro ⟨l, hl⟩
    have := l.isLt
    omega
  · intro h
    exact ⟨⟨n - base, by omega⟩, by dsimp; omega⟩

theorem latin_lower_iff (c : AsciiChar) :
    latin (some .lower) c = true ↔ ∃ l : CaselessLatin, l.lower.toAscii = c := by
  simp only [lower_range, ascii_eq_iff]
  change _ ↔ ∃ l : CaselessLatin, l.lower.toChar.toNat = c.toChar.toNat
  simp only [toNat_toChar]
  exact exists_letterIndex_iff.symm

theorem latin_upper_iff (c : AsciiChar) :
    latin (some .upper) c = true ↔ ∃ l : CaselessLatin, l.upper.toAscii = c := by
  simp only [upper_range, ascii_eq_iff]
  change _ ↔ ∃ l : CaselessLatin, l.upper.toChar.toNat = c.toChar.toNat
  simp only [toNat_toChar]
  exact exists_letterIndex_iff.symm

end CasedLatin

end Silmaril.Proofs.Formats.Grammar.Alphabet
end
