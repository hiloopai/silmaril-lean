module

import Silmaril.Formats.Email.Mime.Transfer

/-! # Checked wire and payload examples for RFC 2045 §§2 and 6 -/

namespace Silmaril.Formats.Email.Mime.Transfer

private def ascii (s : String) : Octets := s.toUTF8.data.toList

-- §6.1 and §6.4. Syntax errors, unknown mechanisms and an absent field have
-- different outcomes. Only the unknown mechanism triggers the media override.
example : Encoding.ofField? none = some .sevenBit := rfl
example : Encoding.ofField? (some "bAsE64") = some .base64 := by decide +kernel
example : Encoding.ofToken? "X-Private" = some (.extension "X-Private") := by decide +kernel
example : Encoding.ofToken? "future-standard" = some (.extension "future-standard") := by decide +kernel
example : (["", "x-", "a/b", "two tokens", "x-ü", "a:b", "qp=", "a\"b", "a\\b", "x-\t"] : List String).all
    (fun t => (Encoding.ofToken? t).isNone) := by decide +kernel
example (wire : Octets) : (.extension "X-Private" : Encoding).disposition = .applicationOctetStream ∧
    decode? .standard (.extension "X-Private") wire = none := ⟨rfl, rfl⟩
example : Encoding.binary.allowedOnComposite && !Encoding.base64.allowedOnComposite := rfl

-- §§2.7–2.10. Bounds apply separately to each physical line.
set_option maxRecDepth 10000 in
example : Domain.sevenBit.Accepts
    (List.replicate 998 65 ++ [13, 10] ++ List.replicate 998 127) := by decide +kernel
set_option maxRecDepth 10000 in
example : ¬ Domain.eightBit.Accepts (List.replicate 999 65) := by decide +kernel
example : decode? .standard .sevenBit [13, 10, 13, 10, 127] = some [13, 10, 13, 10, 127] := by decide
example : decode? .standard .sevenBit [128] = none := by decide
example : decode? .standard .eightBit [255] = some [255] := by decide
example : ([[0], [13], [10], [13, 65], [10, 13]] : List Octets).all
    (fun w => (decode? .standard .eightBit w).isNone) := by decide
example : decode? .standard .binary [0, 10, 255, 13] = some [0, 10, 255, 13] := rfl

-- §6.8. All three tail shapes and the Table 1 alphabet endpoints.
example : B64.encode [] = [] := by decide +kernel
example : B64.encode [102] = ascii "Zg==" := by decide +kernel
example : B64.encode [102, 111] = ascii "Zm8=" := by decide +kernel
example : B64.encode [251, 255, 255] = ascii "+///" := by decide +kernel
example : B64.encode (List.replicate 58 0) = List.replicate 76 65 ++ ascii "\r\nAA==" := by decide +kernel
example : decode? .standard .base64 (ascii "Z \r\ng!" ++ [255] ++ ascii "=\t=") =
    some [102] := by decide
example : decode? .standard .base64 (List.replicate 80 65) = some (List.replicate 60 0) := by decide +kernel
example : (["Zg", "Zg=", "Zg===", "=g==", "Z=g=", "Zg=A", "Zg==AAAA", "Zh==", "Zm9="] :
    List String).all (fun s => (B64.decode? (ascii s)).isNone) := by decide

example : ¬ Generated .binary .base64 (List.replicate 80 65) (List.replicate 60 0) := by
  intro h
  have := B64.Wrapped.unbroken_le h (by decide)
  simp at this

-- The sender may fold in the middle of a quantum. No normalization of the
-- payload occurs when the witness is composed with an inner format.
example : Generated .binary .base64 (ascii "Z\r\ng==") [102] :=
  B64.Wrapped.more [90] (by decide) (B64.Wrapped.last [103, 61, 61] (by decide))

-- §6.7. Literal and escaped A are two sender spellings of the same octet.
example : Generated .text .quotedPrintable (ascii "A=41") [65, 65] :=
  QP.decode?_sound (by decide)
example : QP.Rel .generateText (ascii "A\r\nB") (ascii "A\r\nB") := QP.decode?_sound (by decide)
example : QP.decode? .generateBinary (ascii "A\r\nB") = none := by decide
example : QP.Rel .generateBinary (ascii "=0D=0A=00=FF") [13, 10, 0, 255] := QP.decode?_sound (by decide)
example : QP.decode? .generateText (ascii "=0D=0A") = none := by decide

-- Padding after a soft marker disappears. Whitespace before it remains data.
example : QP.decode? .receive (ascii "a \t= \t\r\nb \t\r\n=20 \t") =
    some (ascii "a \tb\r\n ") := by decide
example : QP.decode? .generateText (ascii "a= \r\nb") = none := by decide
example : QP.decode? .generateText (ascii "a\t") = none := by decide
example : QP.decode? .receive (ascii "a\t") = some (ascii "a") := by decide
example : QP.decode? .receive (ascii "a=\r\n") = some (ascii "a") := by decide
example : QP.decode? .receive (ascii "a=") = none := by decide

-- The marker counts, CRLF does not. Recovery on overlength and lowercase hex
-- is optional. Suspect escapes and forbidden literal octets still fail.
example : QP.decode? .generateText (List.replicate 75 65 ++ ascii "=\r\nB") =
    some (List.replicate 75 65 ++ [66]) := by decide +kernel
example : QP.decode? .receive (List.replicate 76 65 ++ ascii "=\r\nB") = none := by decide +kernel
example : QP.decode? .recover (List.replicate 76 65 ++ ascii "=\r\nB") =
    some (List.replicate 76 65 ++ [66]) := by decide +kernel
example : QP.decode? .receive (ascii "=fF") = none := by decide
example : QP.decode? .recover (ascii "=fF") = some [255] := by decide
example : ([ascii "=GZ", ascii "=0", ascii "a\nb", [127], [255], [0]] : List Octets).all
    (fun w => (QP.decode? .recover w).isNone) := by decide

-- The binary encoder folds only between complete escapes.
example : QP.encodeBinary (List.replicate 25 0 ++ [255]) =
    (List.replicate 25 (ascii "=00")).flatten ++ ascii "=\r\n=FF" := by decide +kernel

-- Cross-encoding witness for a canonical text CRLF (§6.5).
example : Decodes .standard .quotedPrintable (ascii "A\r\nB") [65, 13, 10, 66] ∧
    Decodes .standard .base64 (ascii "QQ0KQg==") [65, 13, 10, 66] :=
  ⟨decode?_iff.mp (by decide), decode?_iff.mp (by decide)⟩

end Silmaril.Formats.Email.Mime.Transfer
