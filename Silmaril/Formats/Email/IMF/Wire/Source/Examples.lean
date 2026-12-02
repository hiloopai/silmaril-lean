module

import all Init.Data.List.SplitOn.Basic
import all Silmaril.Formats.Email.IMF.Wire.Source.Defs
import Silmaril.Formats.Email.IMF.Wire.Source.Thms

/-! Original-file offsets count bytes before any unfolding or Unicode decoding. -/

namespace Silmaril.Formats.Email.IMF.Wire.Source.Examples

private def sample := "X:é\r\nX: a\r\n\tb\r\nTo:a.b@example.org\r\n\r\nbody".toUTF8

private def sampleFrame := Source.frame? .utf8 .modern sample

/-- Repeated field names, a multibyte scalar, a fold, and a partial last body line. -/
example : (do
    let f ← sampleFrame
    let a ← fieldBodySpan? f 0
    let b ← fieldBodySpan? f 1
    let c ← fieldBodySpan? f 2
    let d ← bodySpan? f
    return [a, b, c, d]) = some [⟨2, 2⟩, ⟨8, 6⟩, ⟨19, 15⟩, ⟨38, 4⟩] := by decide +kernel

example : (slice? sample ⟨8, 6⟩ = some " a\r\n\tb".toUTF8) ∧
    slice? sample ⟨38, 4⟩ = some "body".toUTF8 ∧
    ((sampleFrame.bind (fieldBodySpan? · 2)).bind (readSimpleAt? sample)).isSome ∧
    (sampleFrame.bind (fieldBodySpan? · 3)).isNone := by decide +kernel

example : ((Source.frame? .ascii .modern "X:\r\n".toUTF8).map bodySpan?) = some none ∧
    ((Source.frame? .ascii .modern "X:\r\n\r\n".toUTF8).map bodySpan?) = some (some ⟨6, 0⟩) ∧
    slice? "X:\r\n\r\n".toUTF8 ⟨6, 0⟩ = some ByteArray.empty := by decide +kernel

/-- A clipped extract would give a valid address here. The checked window rejects it. -/
example : (readSimpleAt? "To:a@b".toUTF8 ⟨3, 3⟩).isSome ∧
    (readSimpleAt? "To:a@b".toUTF8 ⟨3, 4⟩).isNone ∧
    (readSimpleAt? "To:a..b@d".toUTF8 ⟨3, 6⟩).isNone ∧
    (readSimpleAt? "To:é@d".toUTF8 ⟨3, 4⟩).isNone := by decide +kernel

end Silmaril.Formats.Email.IMF.Wire.Source.Examples
