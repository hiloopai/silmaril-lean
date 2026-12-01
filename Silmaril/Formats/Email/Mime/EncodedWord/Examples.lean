module

import Silmaril.Formats.Email.Mime.EncodedWord
import all Init.Data.List.SplitOn.Basic

/-! # Kernel-checked RFC 2047 wire examples -/

namespace Silmaril.Formats.Email.Mime.EncodedWord

private abbrev bytes := Unicode.utf8
private def subject : Site := ⟨.unstructured, .fieldEdge, .fieldEdge⟩
private def phrase : Site := ⟨.phrase, .fieldEdge, .linearWhitespace⟩
private def comment : Site := ⟨.comment, .commentSyntax, .commentSyntax⟩

-- RFC 2047 §8. Preserve the exact label and the pre-Unicode payload.
example : Decodes phrase (bytes "=?ISO-8859-1?Q?Andr=E9?=")
    ⟨bytes "ISO-8859-1", [65, 110, 100, 114, 233], "André"⟩ :=
  receive_decodes (by decide +kernel)

example : receive subject (bytes "=?uTf-8?b?4piD?=") =
    .decoded ⟨bytes "uTf-8", [0xe2, 0x98, 0x83], "☃"⟩ := by decide +kernel

-- In Q, '_' spells byte 0x20. A literal underscore needs an escape.
example : receive phrase (bytes "=?US-ASCII?q?A_B=5f=3F=3d?=") =
    .decoded ⟨bytes "US-ASCII", bytes "A B_?=", "A B_?="⟩ := by decide +kernel
example : receive subject (bytes "=?UTF-8?Q?(x),.?=") =
    .decoded ⟨bytes "UTF-8", bytes "(x),.", "(x),."⟩ := by decide +kernel
example : ([".", ",", "@", ":"] : List String).all (fun literal =>
    receive phrase (bytes ("=?UTF-8?Q?" ++ literal ++ "?=")) == .malformedContent) := by decide +kernel
example : (["(", ")", "\\"] : List String).all (fun literal =>
    receive comment (bytes ("=?UTF-8?Q?" ++ literal ++ "?=")) == .malformedContent) := by decide +kernel
example : receive comment (bytes "=?UTF-8?Q?=28=29=5C?=") =
    .decoded ⟨bytes "UTF-8", [40, 41, 92], "()\\"⟩ := by decide +kernel

-- Only the IMF grammar knows whether parentheses delimit a structured comment.
example : receive ⟨.unstructured, .joined, .joined⟩ (bytes "=?UTF-8?Q?a?=") = .ordinary ∧
    receive comment (bytes "=?UTF-8?Q?a?=") = .decoded ⟨bytes "UTF-8", [97], "a"⟩ := by decide +kernel
example : receive subject (bytes "(=?UTF-8?Q?a?=)") = .ordinary := by decide +kernel
example : ([Context.unstructured, .comment, .phrase]).all (fun c =>
    receive ⟨c, .linearWhitespace, .joined⟩ (bytes "=?UTF-8?Q?a?=") == .ordinary) := by decide +kernel
example : ([Context.addrSpec, .quotedString, .received, .mimeParameter, .otherStructured]).all
    (fun c => receive ⟨c, .linearWhitespace, .linearWhitespace⟩ (bytes "=?UTF-8?Q?a?=") == .ordinary)
    := by decide +kernel

-- §5 sender separation versus §6.1 receiver recognition of an entire phrase word.
private def abuttingSpecial : Site := ⟨.phrase, .fieldEdge, .phraseToken⟩
example : generate? abuttingSpecial .utf8 .q [97] = none ∧
    receive abuttingSpecial (bytes "=?UTF-8?Q?a?=") = .decoded ⟨bytes "UTF-8", [97], "a"⟩ :=
  by decide +kernel

-- Lexical failures stay ordinary. Valid §2 envelopes with broken transfer
-- content or unsupported encoding get a local diagnostic.
example : (["=?UTF-8?Q??=", "=??Q?a?=", "=?UTF-8??a?=", "=?UTF.8?Q?a?=",
    "=?A\\B?Q?a?=", "=?UTF 8?Q?a?=", "=?UTF-8?Q?a b?=", "=?UTF-8?Q?a\tb?=",
    "=?UTF-8?Q?a?b?=", "=?UTF-8?Q?a=\r\n b?=", "=?UTF-8?Q?é?=", "=?UTF-8?Q?a"]
    : List String).all (fun w => receive subject (bytes w) == .ordinary) := by decide +kernel
example : (["Zg", "Zg=", "Z=g=", "Zg=A", "Zh==", "Zg!=", "Zg==QQ==", "-_=="]
    : List String).all (fun content =>
      receive subject (bytes ("=?UTF-8?B?" ++ content ++ "?=")) == .malformedContent) := by decide +kernel
example : (["=", "=A", "=XZ"] : List String).all (fun content =>
    receive subject (bytes ("=?UTF-8?Q?" ++ content ++ "?=")) == .malformedContent) := by decide +kernel
example : receive subject (bytes "=?UTF-8?X?QQ==?=") = .unsupportedEncoding (bytes "X") := by decide +kernel
example : reservedLiteral .unstructured (bytes "=?UTF-8?Q?=?=") := by decide +kernel

-- The charset is interpreted separately for each word, even when the bytes
-- would form one valid scalar if a recipient concatenated them first.
example : receive subject (bytes "=?UTF-8?Q?=C3?=") = .invalidCharacters (bytes "UTF-8") [195] ∧
    receive subject (bytes "=?UTF-8?B?qQ==?=") = .invalidCharacters (bytes "UTF-8") [169] ∧
    receive subject (bytes "=?UTF-8?Q?=C3=A9?=") = .decoded ⟨bytes "UTF-8", [195, 169], "é"⟩ :=
  by decide +kernel
example : receive subject (bytes "=?US-ASCII?Q?=E9?=") = .invalidCharacters (bytes "US-ASCII") [233] :=
  by decide +kernel
example : receive subject (bytes "=?X-private?B?w6k=?=") = .unsupportedCharset (bytes "X-private") [195, 169] :=
  by decide +kernel
example : receive subject (bytes "=?ISO-2022-JP?Q?=1B=24=42?=") =
    .unsupportedCharset (bytes "ISO-2022-JP") [27, 36, 66] := by decide +kernel

-- §6.2 folded white space disappears only between adjacent recognized words.
private def gap (a sep b : String) : Octets :=
  displayGap (receive ⟨.unstructured, .fieldEdge, .linearWhitespace⟩ (bytes a))
    (bytes sep) (receive ⟨.unstructured, .linearWhitespace, .fieldEdge⟩ (bytes b))

example : gap "=?UTF-8?Q?a?=" " \r\n\t " "=?ISO-8859-1?Q?_b?=" = [] := by decide +kernel
example : gap "ordinary" " \t " "=?UTF-8?Q?b?=" = bytes " \t " ∧
    gap "=?UTF-8?Q?a?=" "\r\n " "ordinary" = bytes "\r\n " := by decide +kernel
example : (["", "\r", "\n", "\r\n", "\r\nx", " \r\n\r\n ", " , "] : List String).all
    (fun sep => !linearWhitespace (bytes sep)) := by decide +kernel

-- The display entry point computes both interior edges from each exact gap.
example : displayRun .comment .commentSyntax .commentSyntax (bytes "=?UTF-8?B?4piD?=")
    [(bytes " \r\n\t", bytes "=?ISO-8859-1?Q?_Andr=E9?="), (bytes "  ", bytes "said")] =
    [.text "☃", .text " André", .source (bytes "  "), .source (bytes "said")] := by decide +kernel
example : displayRun .unstructured .fieldEdge .fieldEdge (bytes "=?UTF-8?Q?=C3?=")
    [(bytes " ", bytes "=?UTF-8?Q?=A9?="), (bytes " ", bytes "=?UTF-8?Q?ok?=")] =
    [.source (bytes "=?UTF-8?Q?=C3?="), .source (bytes "=?UTF-8?Q?=A9?="), .text "ok"] :=
  by decide +kernel
example : displayRun .unstructured .fieldEdge .fieldEdge (bytes "=?UTF-8?Q?a?=")
    [(bytes ",", bytes "=?UTF-8?Q?b?=")] =
    [.source (bytes "=?UTF-8?Q?a?="), .source (bytes ","), .source (bytes "=?UTF-8?Q?b?=")] :=
  by decide +kernel

-- The two complete §8 Subject words use different charsets and a folded gap.
example : displayRun .unstructured .fieldEdge .fieldEdge
    (bytes "=?ISO-8859-1?B?SWYgeW91IGNhbiByZWFkIHRoaXMgeW8=?=")
    [(bytes "\r\n ", bytes "=?ISO-8859-2?B?dSB1bmRlcnN0YW5kIHRoZSBleGFtcGxlLg==?=")] =
    [.text "If you can read this yo", .text "u understand the example."] := by decide +kernel

-- A high octet in a partially supported charset neither hides its ASCII
-- neighbours nor acquires a Latin-1 interpretation. Retain the actual payload.
private def mixedWord := bytes "=?iSo-8859-2?q?A=A1_B?="
example : receive subject mixedWord = .unsupportedCharset (bytes "iSo-8859-2") [65, 161, 32, 66] ∧
    (receive subject mixedWord).display mixedWord = .text "A� B" := by decide +kernel
example : (["ISO-8859-2", "latin2", "iso-8859-6-I", "iso-8859-11", "csISO885916"] : List String).all (fun cs =>
    let w := bytes ("=?" ++ cs ++ "?B?QQ==?=")
    (receive subject w).display w == .text "A") := by decide +kernel
example : (["=?ISO-8859-12?Q?A?=", "=?ISO-8859-2x?Q?A?=", "=?ISO-8859-2?Q?=Z0?="] : List String).all
    (fun s => let w := bytes s; (receive subject w).display w == .source w) := by decide +kernel

-- A presentation fallback never inserts decoded syntax into the parsed field.
example : (receive phrase (bytes "=?UTF-8?Q?=3C?=")).display (bytes "=?UTF-8?Q?=3C?=") =
    .text "<" := by decide +kernel
example : (receive subject (bytes "=?UTF-8?Q?=?=")).display (bytes "=?UTF-8?Q?=?=") =
    .source (bytes "=?UTF-8?Q?=?=") := by decide +kernel
-- RFC 6532 direct UTF-8 is passed back to the IMF layer, including its original bytes.
example : (receive subject (bytes "雪")).display (bytes "雪") = .source [0xe9, 0x9b, 0xaa] := by decide +kernel

private def repeated (n : Nat) : Fields := ⟨bytes "UTF-8", [81], List.replicate n 65⟩
example : (repeated 63).wire.length = 75 ∧ (fields? (repeated 63).wire).isSome ∧
    (repeated 64).wire.length = 76 ∧ fields? (repeated 64).wire = none := by decide +kernel
example : fitsWordField (bytes "Subject:\r\n " ++ (repeated 63).wire) ∧
    ¬fitsWordField (bytes "Subject:\r\n  " ++ (repeated 63).wire) := by decide +kernel

-- Both sender profiles have nonempty images. Empty, fragmented or oversized
-- payloads do not generate a word.
example : generate? phrase .latin1 .q [233] = some (bytes "=?ISO-8859-1?Q?=E9?=") ∧
    generate? comment .utf8 .b (bytes "☃") = some (bytes "=?UTF-8?B?4piD?=") := by decide +kernel
example : generate? subject .utf8 .q [195] = none ∧ generate? subject .usAscii .b [] = none ∧
    generate? subject .utf8 .q (List.replicate 22 65) = none := by decide +kernel

end Silmaril.Formats.Email.Mime.EncodedWord
