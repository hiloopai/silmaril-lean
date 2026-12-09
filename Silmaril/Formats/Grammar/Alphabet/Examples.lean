module

import Silmaril.Formats.Grammar.Alphabet.Thms

/-! Kernel-checked examples of the finite carriers and single-character profiles. -/

namespace Silmaril.Formats.Grammar.Alphabet.Examples

example : Digit.ofByte? 0x30 = some 0 ∧ Digit.ofChar? '9' = some 9 := by decide +kernel
example : Digit.ofByte? 0x2F = none ∧ Digit.ofByte? 0x3A = none := by decide +kernel
example : Digit.ofChar? '９' = none := by decide +kernel

example : CasedLatin.ofChar? 'A' = some ((0 : CaselessLatin).upper) ∧
    CasedLatin.ofByte? 0x7A = some ((25 : CaselessLatin).lower) := by decide +kernel
example : CasedLatin.ofByte? 0x40 = none ∧ CasedLatin.ofByte? 0x5B = none ∧
    CasedLatin.ofByte? 0x60 = none ∧ CasedLatin.ofByte? 0x7B = none := by decide +kernel
example : CasedLatin.ofChar? 'é' = none := by decide +kernel
example : (CasedLatin.ofChar? 'Z').map CasedLatin.fold = some 25 ∧
    (CasedLatin.ofChar? 'z').map CasedLatin.fold = some 25 := by decide +kernel
example : (25 : CaselessLatin).upper.toChar ≠ (25 : CaselessLatin).lower.toChar := by
  decide +kernel

example : AsciiClass.testChar alnum 'Z' = true ∧
    AsciiClass.testChar alnum '0' = true ∧
    AsciiClass.testChar alnum '_' = false := by decide +kernel
example : (alnum (some .lower)).testChar 'z' = true ∧
    (alnum (some .lower)).testChar 'Z' = false := by decide +kernel

example : AsciiClass.testByte cIdentifierStart 0x5F = true ∧
    AsciiClass.testByte cIdentifierStart 0x30 = false ∧
    AsciiClass.testByte cIdentifierContinue 0x30 = true := by decide +kernel

example : (cIdentifierContinue (some .lower)).testChar 'a' = true ∧
    (cIdentifierContinue (some .lower)).testChar 'A' = false ∧
    (cIdentifierContinue (some .lower)).testChar '9' = true ∧
    (cIdentifierContinue (some .lower) false).testChar '9' = false := by decide +kernel

example : (cIdentifierStart (some .upper)).testChar 'A' = true ∧
    (cIdentifierStart (some .upper)).testChar 'a' = false ∧
    (cIdentifierContinue (some .upper) false).testChar '_' = true := by decide +kernel

example : AsciiClass.testChar cIdentifierStart 'é' = false ∧
    AsciiClass.testChar cIdentifierContinue '$' = false ∧
    AsciiClass.testByte cIdentifierContinue 0xE9 = false := by decide +kernel

-- Even the universal class on checked ASCII rejects non-ASCII inputs.
example : AsciiClass.testByte (fun _ => true) 0x7F = true ∧
    AsciiClass.testByte (fun _ => true) 0x80 = false ∧
    AsciiClass.testChar (fun _ => true) 'Ā' = false := by decide +kernel

end Silmaril.Formats.Grammar.Alphabet.Examples
