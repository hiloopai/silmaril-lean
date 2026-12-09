module

public import Silmaril.Prelude.Bytes.Literal.Syntax
meta import Lean.Elab.Command

/-! # Checked examples and negative tests for scoped byte literals (`b"..."`)

Exercises:
* Scoping: outside `open scoped Silmaril.ByteLiteral`, `b` has no special literal meaning.
* Positive exact-byte cases across `ByteArray`, `List UInt8`, `KBytes`, and
  `{t : KBytes // t.wf = true}`, including empty `b""`, zero `\x00`, `b"\x00\xFF hello\x01"`,
  escaped `\"` / `\\` / `\\x41`, exact two hex digits `\x000`, ASCII, and 2/3/4-byte UTF-8
  of raw non-ASCII characters (`é`, `ÿ`, `€`, `🦀`) contrasted with `\xFF`.
* Polymorphic `[OfBytes α]`, default `ByteArray`, deferred inference, and identifier
  non-interference (`fun b => ...`, `b "arg"`, and another scoped prefix notation).
* Negative cases at all three layers: pure checked frontend (`parseBody` / `parseRawLit`),
  elaboration (`#guard_msgs` for disallowed escapes and partial non-surjective types), and
  Lean's parser (`runParserCategory` for lexer-rejected malformed escapes `\0`, `\x`, `\x0`,
  `\xGG`, `\q`).
-/

@[expose] public section

/-! ## Outside scope: `b` is ordinary syntax -/

section OutsideScope

private def b (s : String) : String := s

example : b "hello" = "hello" := rfl

section OutsideLexerCheck

open Lean Elab Command

local elab "#check_bytelit_outside_scope" : command => do
  let env ← getEnv
  match Parser.runParserCategory env `term "b\"\\x00\"" "<outside-scope-test>" with
  | .error _ => pure ()
  | .ok stx =>
    throwError "expected `b\"\\x00\"` to be rejected outside `open scoped Silmaril.ByteLiteral`, got {stx}"

#check_bytelit_outside_scope

end OutsideLexerCheck

end OutsideScope

namespace Silmaril.ByteLiteral.Examples

open Silmaril

/-! ## Inside scope: positive exact-byte examples -/

section InsideScope

open scoped Silmaril.ByteLiteral

/-! ### Prompt reference literal across all four carriers -/

private def sampleList : List UInt8 := b"\x00\xFF hello\x01"
private def sampleArray : ByteArray := b"\x00\xFF hello\x01"
private def sampleKBytes : KBytes := b"\x00\xFF hello\x01"
private def sampleWfKBytes : {t : KBytes // t.wf = true} := b"\x00\xFF hello\x01"

example : sampleList = [0x00, 0xFF, 0x20, 0x68, 0x65, 0x6C, 0x6C, 0x6F, 0x01] := rfl
example : sampleArray.data.toList = [0x00, 0xFF, 0x20, 0x68, 0x65, 0x6C, 0x6C, 0x6F, 0x01] := rfl
example : sampleArray.size = 9 := rfl

-- `KBytes` elaborates directly to the canonical packed little-endian leaf:
example : sampleKBytes = KBytes.leaf 9 0x016f6c6c656820ff00 := rfl
example : sampleKBytes = OfBytes.ofBytes sampleList := rfl
example : sampleKBytes.wf = true := rfl
example : sampleKBytes.len = 9 := rfl
example : sampleKBytes.toList = [0x00, 0xFF, 0x20, 0x68, 0x65, 0x6C, 0x6C, 0x6F, 0x01] := by
  decide +kernel
example : sampleKBytes.readLE 0 2 = some 0xFF00 := by decide +kernel
example : sampleKBytes.readLE 8 1 = some 0x01 := by decide +kernel

example : sampleWfKBytes.1 = sampleKBytes := rfl
example : BytesLike.toByteList sampleWfKBytes = sampleList := by decide +kernel

/-! ### Empty and zero-byte literals -/

example : (b"" : List UInt8) = [] := rfl
example : (b"" : ByteArray) = ByteArray.empty := rfl
example : (b"" : KBytes) = KBytes.empty := rfl
example : (b"" : {t : KBytes // t.wf = true}).1 = KBytes.empty := rfl

example : (b"\x00" : List UInt8) = [0x00] := rfl
example : (b"\x00" : ByteArray).data.toList = [0x00] := rfl
example : (b"\x00" : KBytes) = KBytes.leaf 1 0 := rfl
example : (b"\x00\x00" : List UInt8) = [0x00, 0x00] := rfl

/-! ### Literal quote, backslash, and single escape layer -/

example : (b"\"" : List UInt8) = [0x22] := rfl
example : (b"\\" : List UInt8) = [0x5C] := rfl
example : (b"a\"b\\c" : List UInt8) = [0x61, 0x22, 0x62, 0x5C, 0x63] := rfl
-- Single escape layer: `\\x41` is literal `\` followed by ASCII `x41`, NOT byte `0x41`.
example : (b"\\x41" : List UInt8) = [0x5C, 0x78, 0x34, 0x31] := rfl
example : (b"\\\"" : List UInt8) = [0x5C, 0x22] := rfl

/-! ### Exact two hex digits (upper, lower, mixed, and trailing digits) -/

example : (b"\x00\x09\x0a\x0F\x7f\x80\xFE\xff" : List UInt8) =
    [0x00, 0x09, 0x0A, 0x0F, 0x7F, 0x80, 0xFE, 0xFF] := rfl
-- `\x` consumes exact two hex digits; the third digit is a literal ASCII byte:
example : (b"\x000" : List UInt8) = [0x00, 0x30] := rfl
example : (b"\x0aA" : List UInt8) = [0x0A, 0x41] := rfl
example : (b"\xff0" : List UInt8) = [0xFF, 0x30] := rfl

/-! ### ASCII and UTF-8 of raw non-ASCII characters -/

example : (b"Hi '0'!" : List UInt8) = [0x48, 0x69, 0x20, 0x27, 0x30, 0x27, 0x21] := rfl

-- 2-byte UTF-8 (U+00E9, U+00FF):
example : (b"é" : List UInt8) = [0xC3, 0xA9] := rfl
example : (b"ÿ" : List UInt8) = [0xC3, 0xBF] := rfl
-- Raw `ÿ` (UTF-8 `[0xC3, 0xBF]`) is strictly distinct from raw byte `\xFF` (`[0xFF]`):
example : (b"ÿ" : List UInt8) = b"\xC3\xBF" := rfl
example : (b"ÿ" : List UInt8) ≠ b"\xFF" := by decide
example : (b"ÿ" : ByteArray).data.toList = [0xC3, 0xBF] := rfl
example : (b"ÿ" : KBytes).toList = [0xC3, 0xBF] := by decide +kernel

-- 3-byte UTF-8 (U+20AC `€`) and 4-byte UTF-8 (U+1F980 `🦀`):
example : (b"€" : List UInt8) = [0xE2, 0x82, 0xAC] := rfl
example : (b"🦀" : List UInt8) = [0xF0, 0x9F, 0xA6, 0x80] := rfl

-- Mixed non-UTF-8 raw hex bytes and raw non-ASCII UTF-8 in one literal:
example : (b"\x00é\xFF🦀" : List UInt8) =
    [0x00, 0xC3, 0xA9, 0xFF, 0xF0, 0x9F, 0xA6, 0x80] := rfl
example : (b"\x00é\xFF🦀" : ByteArray).size = 8 := rfl
example : (b"\x00é\xFF🦀" : KBytes).len = 8 := rfl
example : (b"\x00é\xFF🦀" : KBytes).toList =
    [0x00, 0xC3, 0xA9, 0xFF, 0xF0, 0x9F, 0xA6, 0x80] := by decide +kernel

/-! ### Polymorphism, default type, deferred inference, and aliases -/

private def polyLit {α : Type} [BytesLike α] [OfBytes α] : α := b"\x00\xFF hello\x01"

example : (polyLit : List UInt8) = sampleList := rfl
example : (polyLit : ByteArray) = sampleArray := rfl
example : (polyLit : KBytes) = sampleKBytes := rfl
example : (polyLit : {t : KBytes // t.wf = true}) = sampleWfKBytes := rfl

-- Unconstrained literal defaults to `ByteArray`:
private def defaultLit := b"\x01\x02"
example : (defaultLit : ByteArray).data.toList = [0x01, 0x02] := rfl
example : b"hello".size = 5 := rfl

-- Deferred type inference from downstream consumer:
private def takeKBytes (k : KBytes) : Nat := k.len
private def takeList (xs : List UInt8) : Nat := xs.length

example : (let x := b"\x01\x02\x03"; takeKBytes x) = 3 := rfl
example : (let x := b"\x01\x02\x03"; takeList x) = 3 := rfl

-- Reducible `abbrev` alias receives direct elaboration:
private abbrev Octets := List UInt8
example : (b"\x01\xFF" : Octets) = [0x01, 0xFF] := rfl

/-! ### Identifier non-interference inside scope -/

private def varB (b : Nat) : Nat := b + 1
private def fnB (b : String → Nat) : Nat := b "hello"
private def shadowB (b : Nat) : List UInt8 × Nat := (b"\x00", b)

example : varB 41 = 42 := rfl
example : fnB String.length = 5 := rfl
example : shadowB 7 = ([0x00], 7) := rfl
example : r"\x00" = "\\x00" := rfl
example : s!"a{"b"}" = "ab" := rfl

/-! ## Negative examples: pure checked frontend (`parseBody` / `parseRawLit`) -/

example : parseBody "\\0" = .error (.unsupportedEscape 0 '0') := rfl
example : parseBody "\\n" = .error (.unsupportedEscape 0 'n') := rfl
example : parseBody "\\r" = .error (.unsupportedEscape 0 'r') := rfl
example : parseBody "\\t" = .error (.unsupportedEscape 0 't') := rfl
example : parseBody "\\'" = .error (.unsupportedEscape 0 '\'') := rfl
example : parseBody "\\u0041" = .error (.unsupportedEscape 0 'u') := rfl
example : parseBody "\\\n  a" = .error (.unsupportedEscape 0 '\n') := rfl
example : parseBody "\\q" = .error (.unsupportedEscape 0 'q') := rfl
example : parseBody "\\x" = .error (.incompleteHexEscape 0) := rfl
example : parseBody "\\x0" = .error (.incompleteHexEscape 0) := rfl
example : parseBody "\\xGG" = .error (.invalidHexDigit 2 'G') := rfl
example : parseBody "\\x0G" = .error (.invalidHexDigit 3 'G') := rfl
example : parseBody "\\xG0" = .error (.invalidHexDigit 2 'G') := rfl
example : parseBody "\\" = .error (.danglingBackslash 0) := rfl
example : parseBody "ab\"" = .error (.unescapedQuote 2) := rfl
example : parseRawLit "r\"abc\"" = .error .missingQuotes := rfl
example : parseRawLit "abc" = .error .missingQuotes := rfl

/-! ## Negative examples: elaborator rejection of disallowed escapes -/

/--
error: unsupported escape `\u` at character offset 0; use `\xHH` for raw bytes or literal UTF-8 characters
-/
#guard_msgs in
#check (b"\u0041" : List UInt8)

/--
error: unsupported escape `\n` at character offset 0; write LF explicitly as `\x0A`
-/
#guard_msgs in
#check (b"\n" : List UInt8)

/--
error: unsupported escape `\r` at character offset 0; write CR explicitly as `\x0D`
-/
#guard_msgs in
#check (b"\r" : List UInt8)

/--
error: unsupported escape `\t` at character offset 0; write TAB explicitly as `\x09`
-/
#guard_msgs in
#check (b"\t" : List UInt8)

/--
error: unsupported escape `\'` at character offset 0; write a literal `'` or `\x27`
-/
#guard_msgs in
#check (b"\'" : List UInt8)

/--
error: unsupported string-gap escape `\<newline>` at character offset 1; only `\"`, `\\`, and `\xHH` are allowed
-/
#guard_msgs in
#check (b"a\
  b" : List UInt8)

/-! ## Negative examples: partial (non-surjective) types have no total `OfBytes` -/

/-- A partial byte carrier accepting only 7-bit ASCII byte lists. -/
private abbrev AsciiBytes := {bs : List UInt8 // ∀ b ∈ bs, b.toNat < 128}

private instance : BytesLike AsciiBytes where
  denote a bs := a.1 = bs

private theorem asciiBytes_not_surjective : ¬ BytesLike.Surjective AsciiBytes := by
  intro h
  obtain ⟨⟨bs, hascii⟩, heq⟩ := h.surjective [0xFF]
  change bs = [0xFF] at heq
  have hmem : (0xFF : UInt8) ∈ bs := by rw [heq]; exact List.mem_cons_self ..
  have hlt := hascii 0xFF hmem
  exact absurd hlt (by decide)

/-- Formal impossibility: `AsciiBytes` admits no total `OfBytes` instance. -/
private theorem asciiBytes_no_ofBytes : OfBytes AsciiBytes → False :=
  OfBytes.not_ofBytes_of_not_surjective asciiBytes_not_surjective

/--
error: failed to synthesize instance of type class
  OfBytes AsciiBytes

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#check (b"\xFF" : AsciiBytes)

/--
error: failed to synthesize instance of type class
  OfBytes AsciiBytes

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#check (b"hi" : AsciiBytes)

/--
error: failed to synthesize instance of type class
  OfBytes { t // t.len = 2 }

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#check (b"\x00\x01" : {t : KBytes // t.len = 2})

/-! ## Negative examples: Lean lexer rejection of malformed escapes in surface `b"..."` -/

section LexerChecks

open Lean Elab Command

meta def expectTermParseError (input : String) : CommandElabM Unit := do
  let env ← getEnv
  match Parser.runParserCategory env `term input "<byte-literal-test>" with
  | .error _ => pure ()
  | .ok stx => throwError "expected parse error for `{input}`, but parsed as {stx}"

meta def expectTermParseOk (input : String) : CommandElabM Unit := do
  let env ← getEnv
  match Parser.runParserCategory env `term input "<byte-literal-test>" with
  | .ok stx =>
    unless stx.getKind == ``Silmaril.ByteLiteral.byteLit do
      throwError "expected `Silmaril.ByteLiteral.byteLit` for `{input}`, got `{stx.getKind}`"
  | .error msg => throwError "expected `{input}` to parse, but failed: {msg}"

local elab "#check_bytelit_lexer" : command => do
  expectTermParseOk "b\"\\x00\\xFF hello\\x01\""
  expectTermParseOk "b\"\\\"\\\\\""
  expectTermParseOk "b\"é🦀\""
  expectTermParseError "b\"\\0\""
  expectTermParseError "b\"\\x\""
  expectTermParseError "b\"\\x0\""
  expectTermParseError "b\"\\xGG\""
  expectTermParseError "b\"\\x0G\""
  expectTermParseError "b\"\\q\""

#check_bytelit_lexer

end LexerChecks

end InsideScope

end Silmaril.ByteLiteral.Examples

namespace TaggedString

-- This reader shares the old byte parser's broad lexical shape.
scoped macro (name := taggedString) ident noWs str : term => `("tagged")

end TaggedString

section CoexistingScopes

open scoped TaggedString

private def tag (value : String) : String := value

example : tag"input" = "tagged" := rfl

open scoped Silmaril.ByteLiteral

example : (tag"input", (b"\xFF" : List UInt8)) = ("tagged", [0xFF]) := rfl
example : tag "input" = "input" := rfl

end CoexistingScopes

/-! ## Unrelated namespace: `open scoped Silmaril.ByteLiteral` alone suffices -/

section UnrelatedCaller

open scoped Silmaril.ByteLiteral

example : (b"\x00\xFF hello\x01" : ByteArray).data.toList =
    [0x00, 0xFF, 0x20, 0x68, 0x65, 0x6C, 0x6C, 0x6F, 0x01] := rfl
example : (b"\x00\xFF hello\x01" : List UInt8) =
    [0x00, 0xFF, 0x20, 0x68, 0x65, 0x6C, 0x6C, 0x6F, 0x01] := rfl
example : (b"\x00\xFF hello\x01" : Silmaril.KBytes) =
    Silmaril.KBytes.leaf 9 0x016f6c6c656820ff00 := rfl
example : (b"\x00\xFF hello\x01" : {t : Silmaril.KBytes // t.wf = true}).1 =
    Silmaril.KBytes.leaf 9 0x016f6c6c656820ff00 := rfl
example : (b"é🦀").data.toList = [0xC3, 0xA9, 0xF0, 0x9F, 0xA6, 0x80] := rfl

end UnrelatedCaller
