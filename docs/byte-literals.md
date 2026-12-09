# Scoped byte literals (`b"..."`)

Import [`Silmaril.Prelude.Bytes.Literal.Syntax`](../Silmaril/Prelude/Bytes/Literal/Syntax.lean)
and open the scope with `open scoped Silmaril.ByteLiteral` to write concise byte literals with a
single user-visible escape layer:

```lean
import Silmaril.Prelude.Bytes.Literal.Syntax

open scoped Silmaril.ByteLiteral

def asArray  : ByteArray                          := b"\x00\xFF hello\x01"
def asList   : List UInt8                         := b"\x00\xFF hello\x01"
def asKBytes : Silmaril.KBytes                    := b"\x00\xFF hello\x01"
def asWf     : {t : Silmaril.KBytes // t.wf = true} := b"\x00\xFF hello\x01"
```

Pure runtime and proof callers that do not need the syntax elaborator can import
[`Silmaril.Prelude.Bytes.Literal.Defs`](../Silmaril/Prelude/Bytes/Literal/Defs.lean) or
[`Silmaril.Prelude.Bytes.Literal.Thms`](../Silmaril/Prelude/Bytes/Literal/Thms.lean) without
pulling in `Lean.Elab`.

## Escape grammar and character encoding

All `b"..."` literals pass their raw quoted source token (never `decodeStrLit`) through one
kernel-checked frontend, `Silmaril.ByteLiteral.parseRawLit` (wrapping `parseBody` / `parseChars`):

| Source form | Meaning | Exact bytes |
| --- | --- | --- |
| `""` (`b""`) | Empty (zero-length) byte sequence | `[]` |
| `\"` | Literal double quote | `[0x22]` |
| `\\` | Literal backslash (`b"\\x41"` is `\` then `x41`) | `[0x5C]` |
| `\xHH` | **Exact two** ASCII hex digits (`0–9`, `a–f`, `A–F`), including zero `\x00` and `\xFF` | `[0xHH]` |
| `\x000` | `\x00` followed by literal ASCII `'0'` (no greediness past two hex digits) | `[0x00, 0x30]` |
| Raw ASCII (`< 0x80`, not `"` or `\`) | Single ASCII octet (`parseBody_plain_ascii`) | `[UInt8.ofNat c.toNat]` |
| Raw non-ASCII (`≥ 0x80`) | UTF-8 bytes via `String.utf8EncodeChar` (`parseBody_plain_utf8`) | e.g. `é` → `[0xC3, 0xA9]`, `ÿ` → `[0xC3, 0xBF]`, `€` → `[0xE2, 0x82, 0xAC]`, `🦀` → `[0xF0, 0x9F, 0xA6, 0x80]` |

Reading the raw source atom keeps byte escapes and Unicode characters strictly separate:
`b"\xFF"` is the single byte `[0xFF]`, whereas `b"ÿ"` (U+00FF) is its two-byte UTF-8 encoding
`[0xC3, 0xBF]` (equal to `b"\xC3\xBF"`). Raw hex escapes and raw UTF-8 characters can be freely
mixed in one literal (`b"\x00é\xFF🦀"`), so literals need not be valid UTF-8 overall. Because Lean
normalizes source file line endings to LF (`0x0A`), write explicit CRLF sequences as `\x0D\x0A`.

### Zero and malformed cases

- **Zero:** `b""` is the empty byte sequence `[]` and `b"\x00"` is the single NUL byte `[0x00]`.
  `b"\0"` is **rejected** (write `\x00`).
- **Rejected by Lean's string lexer and by `parseBody` / `parseRawLit`:** `\0`, truncated `\x` or
  `\x0`, non-hex `\xGG` / `\x0G` / `\xG0`, and unknown escapes such as `\q`.
- **Rejected by `parseRawLit` during elaboration (and by `parseBody`):** Lean string escapes
  outside the byte-literal grammar — `\n` (use `\x0A`), `\r` (use `\x0D`), `\t` (use `\x09`),
  `\'` (use literal `'` or `\x27`), `\uHHHH` (ambiguous byte vs. UTF-8; use `\xHH` or literal
  UTF-8), string gaps `\<newline>`, and raw strings `r"..."`.
- **Rejected by `parseBody` directly:** unescaped `"` inside the body and a trailing dangling `\`.

## Scopes and non-interference

- The syntax is **scoped** to `Silmaril.ByteLiteral`. Importing the module does not activate
  `b"..."` until `open scoped Silmaril.ByteLiteral` is in effect (or inside `namespace
  Silmaril.ByteLiteral`).
- The parser matches the exact non-reserved token `b` immediately before the quote.
  Ordinary uses such as `fun b => b + 1` and `b "arg"` keep their meanings alongside other
  scoped prefix notations, raw strings `r"..."`, and interpolated strings `s!"..."`.
- The legacy unscoped `Silmaril.Data.ByteString` macro targets `List (BitVec 8)` and is
  independent; avoid opening `Silmaril.ByteLiteral` in a section that also relies on
  `Silmaril.Data.ByteString`'s `b"..."`.

## Types and partial carriers

Typed construction is governed by `Silmaril.ByteLiteral.OfBytes α` (requiring `[BytesLike α]` and
`sound : ∀ bs, BytesLike.denote (ofBytes bs) bs`):

| Target type | Elaborated form | Notes |
| --- | --- | --- |
| `ByteArray` | `ByteArray.mk #[…]` | `@[default_instance]` when no expected type is constrained (e.g. `let x := b"hi"` or `b"hi".size`). |
| `List UInt8` | `[…]` | Direct `UInt8.ofNat` list literal. |
| `Silmaril.KBytes` | Canonical 4 KiB packed `KBytes.leaf`/`node` tree | Definitionally equal to `KBytes.ofList bs`; `wf = true` and `toList = bs` hold by kernel reduction (`KBytes.wf_ofList`, `KBytes.toList_ofList`). |
| `{t : Silmaril.KBytes // t.wf = true}` | `⟨tree, rfl⟩` | Total well-formed `KBytes` subtype. |
| Polymorphic `[BytesLike α] [OfBytes α]` | `OfBytes.ofBytes […]` | Also handles deferred type inference (`let x := b"…"; takesKBytes x`) and downstream total carriers. |

`OfBytes` requires surjectivity onto all of `List UInt8` (`OfBytes.surjective`). Partial carriers
whose `BytesLike.denote` image is a proper subset of `List UInt8` (such as 7-bit checked ASCII or
validated UTF-8) provably admit no `OfBytes` instance (`OfBytes.not_ofBytes_of_not_surjective`)
and are rejected at elaboration time rather than receiving a blanket total constructor.

## Verification

Check the frontend, proofs, scoped syntax, and positive/negative examples (including UTF-8 and
partial-type rejection) with the pinned toolchain:

```sh
lake build --wfail +Silmaril.Prelude.Bytes.Literal.Examples
```

See [`Silmaril/Prelude/Bytes/Literal/Examples.lean`](../Silmaril/Prelude/Bytes/Literal/Examples.lean)
for the complete checked test suite.
