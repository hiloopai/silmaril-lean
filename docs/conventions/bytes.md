# Bytes, Byte Arrays, Slices, and Text Boundaries

Back to [Silmaril Conventions](README.md).

## 1. Scope and status

This convention governs how to represent finite byte sequences, byte slices/spans, mutable-style
byte updates, polymorphic byte views, and the boundary between raw bytes and Unicode/ASCII text in
Silmaril.

- **Out of scope here:** individual format wire layouts and standard-clause coverage live in
  [`docs/formats/languages.md`](../formats/languages.md),
  [`docs/projects/formats/format-languages.md`](../projects/formats/format-languages.md), and topic guides under
  `docs/projects/`.
- **Provenance:** Every type, adapter, theorem, and counterexample cited below is kernel-checked on
  merged `main` unless explicitly marked as a **Gap** or **Proposal** in Section 6.

## 2. Recommended default

Silmaril uses **three distinct standard byte carriers** because proof-side algebra, compiled
runtime storage, and kernel-evaluated binary artifacts have different cost models:

1. **Specifications, byte languages, and proof-friendly views:** `List UInt8` (and Mathlib
   `Language UInt8`, aliased as `Silmaril.Formats.Accept.ByteLang` in
   [`Silmaril/Formats/Accept/Defs.lean`](../../Silmaril/Formats/Accept/Defs.lean)).
2. **Compact runtime byte strings with proof-friendly list bridge and checked slicing:**
   `Silmaril.Formats.Bytes` ([`Silmaril/Formats/Bytes.lean`](../../Silmaril/Formats/Bytes.lean)) —
   a thin `ByteArray` wrapper with `toList`/`ofList`, extensionality (`Bytes.ext`), and checked
   half-open slicing (`Bytes.slice?`). Use raw `ByteArray` directly only at Lean core / FFI /
   in-place cursor boundaries (such as [`Silmaril.Parse.ByteParse`](../../Silmaril/Parse/ByteParse/Defs.lean)).
3. **Large kernel-checked binary artifacts (ELF images, Wasm binaries, fixture blobs, patched
   memories):** `Silmaril.KBytes`
   ([`Silmaril/Prelude/Bytes/Defs.lean`](../../Silmaril/Prelude/Bytes/Defs.lean),
   [`Thms.lean`](../../Silmaril/Prelude/Bytes/Thms.lean)), materialized from files via `kbytes_def`
   ([`Silmaril/Prelude/Bytes/Elab/Defs.lean`](../../Silmaril/Prelude/Bytes/Elab/Defs.lean)).

For text-over-bytes, the default encoding is **UTF-8** (`Silmaril.Formats.Utf8`,
[`Defs.lean`](../../Silmaril/Formats/Utf8/Defs.lean),
[`Thms.lean`](../../Silmaril/Formats/Utf8/Thms.lean)); for strictly 7-bit ASCII carriers, use
checked `Silmaril.Formats.Ascii.Checked.Char` and `Text`
([`Silmaril/Formats/Ascii/Checked/Defs.lean`](../../Silmaril/Formats/Ascii/Checked/Defs.lean),
[`Thms.lean`](../../Silmaril/Formats/Ascii/Checked/Thms.lean)).

## 3. Decision matrix (alternatives and when to choose which)

| Need / workload | Choice | Header import | Key guarantee / trade-off |
| --- | --- | --- | --- |
| Specification of a byte operation, language, or token family | `List UInt8` / `ByteLang` | `Silmaril.Formats.Accept.Defs` | Canonical proof normal form; `KBytes.toList`, `Formats.Bytes.toList`, and `BytesLike` all specify against `List UInt8`. O(n) random access. |
| Compact runtime byte string with checked slicing and list proofs | `Silmaril.Formats.Bytes` | `Silmaril.Formats.Bytes` | Backed by `ByteArray`; `toList_ofList`, `ofList_toList`, `ext`, `append_inj`, checked `slice?` (returns `none` on out-of-range/reversed bounds; never clamps). |
| Zero-copy in-place binary parsing cursor | `ByteArray` + `(stop pos : Nat)` | `Silmaril.Parse.ByteParse.Defs` | Unboxed `Nat` offsets, no `List UInt8` conversion, bounded window `sized n`. Requires explicit bounds proofs at cursor primitives. |
| Kernel-evaluated reads/slices/equality on large blobs | `Silmaril.KBytes` | `Silmaril.Prelude.Bytes.Thms` | Binary tree of packed little-endian `Nat` leaves (GMP-accelerated in kernel); `readLE`, rope `++`, subtree-sharing `slice`, `canon c`. Requires `t.wf = true` for cached-length operations. |
| Persistent functional writes / memory patching in the kernel | `KBytes.write` / `writeLE?` | `Silmaril.Prelude.Bytes.Write.Thms` | Path-copying update preserving tree shape, `wf`, `leafBound c`, and `normal`; shares untouched subtrees. Prefer over `ropeWrite` when repeated writes occur. |
| Exactly 512 bytes as one bounded number (sectors) | `Silmaril.Sector` | `Silmaril.Prelude.Sector.Thms` | `val < 2 ^ 4096`, little-endian (byte 0 least significant); checked `ofNat?`/`ofListLE?` vs wrapping `ofNatWrap`; `Vector UInt8 512` round trips in both byte orders; `getByte`/`setByte` laws; `<` is `memcmp` order of the big-endian bytes. |
| The 1024 input bytes of one BLAKE3 chunk as two sectors | `Silmaril.Blake3Page` | `Silmaril.Prelude.Sector.Page.Thms` | `first` = bytes 0–511, `second` = 512–1023 (stream order); `toNat < 2 ^ 8192` is their little-endian value (`toNat_eq_leVal`, `getByte_eq`), so a bounded-number 1024-byte chunk converts by `toNat`/`ofNatWrap`; `<` is lexicographic on `(second, first)` and `memcmp` on `toListBE`. No hashing. |
| Raw binary text with cached LF / line / word counts (no UTF-8 assumption) | `KLBytes` / `KWBytes` (spec: `ByteText`) | `Silmaril.Prelude.KLBytes.Thms`, `Silmaril.Prelude.KWBytes.Thms`, `Silmaril.Prelude.ByteText.Thms` | Preserves arbitrary bytes including NUL and invalid UTF-8; O(1) cached `append` without rescanning; lossless LF-terminated `lines`, lossy C-locale `words`. |
| Half-open coordinate spans & multi-file source ranges | `Span` / `Relative` / `SignedRelative` / `EndRelative`, `FileSpan` | `Silmaril.Prelude.Span.Thms`, `Silmaril.Prelude.Span.KBytes.Thms`, `Silmaril.Formats.FileSpan.Defs` | Checked `ofBounds`, `Fits`, `Within`, `reconstruct`/`erase` round-trips, `KBytes.sliceSpan?`, `FileSpan.hull`. Empty spans `[p, p)` do not `Overlaps` anything. |
| Polymorphic byte denotation allowing partiality or non-unique spellings | `Silmaril.BytesLike` | `Silmaril.Prelude.Bytes.Like` | Relational `denote : α → List UInt8 → Prop` with opt-in `Functional`, `Total`, `Surjective`, `Injective`, `BytesToList`, `PartialEncoder`, `FromByteList`. Raw `KBytes` is partial (`wf = true`); `{t : KBytes // t.wf = true}` is total. |
| Polymorphic byte-language membership (`b ∈ᴮ L`) | `Silmaril.Formats.Accept.BytesLike` / `LawfulBytesLike` | `Silmaril.Formats.Accept.Defs` | Total projection `toBytes : β → List UInt8` for Mathlib `Language UInt8` membership. `KBytes` projects via `KBytes.toList` directly. |
| Validated UTF-8 bytes ↔ `String` / `List Char` | `Silmaril.Formats.Utf8` / `Silmaril.Unicode` | `Silmaril.Formats.Utf8.Thms`, `Silmaril.Encoding.Unicode` | Unicode Table 3-7 / RFC 3629; bridges directly to Lean core `ByteArray.IsValidUTF8`, `ByteArray.validateUTF8`, `String.fromUTF8?`. |
| Strictly 7-bit ASCII characters / text (no truncation) | `Silmaril.Formats.Ascii.Checked.{Char,Text}` | `Silmaril.Formats.Ascii.Checked.Thms` | Rejects codes `≥ 0x80` before constructing `Char`/`UInt8`; round-trips with `String`, `List Char`, `List UInt8`, and UTF-8. |
| UTF-16 code units or BOM-aware UTF-16 byte schemes | `Silmaril.Formats.Utf16` | `Silmaril.Formats.Utf16.Thms` | Separates explicit-endian `language .big`/`.little` (keeps `U+FEFF`) from BOM-interpreting `schemeLanguage` (Unicode §3.10, RFC 2781 §4.3). |

## 4. Canonical relationships, invariants, and laws

### 4.1 Invariants, equality, and ownership/sharing on `KBytes`

`Silmaril.KBytes` separates **three distinct invariants**
([`Silmaril/Prelude/Bytes/Write/Defs.lean`](../../Silmaril/Prelude/Bytes/Write/Defs.lean)) and
**two distinct equalities**
([`Silmaril/Prelude/Bytes/Equiv/Defs.lean`](../../Silmaril/Prelude/Bytes/Equiv/Defs.lean),
[`Thms.lean`](../../Silmaril/Prelude/Bytes/Equiv/Thms.lean)):

- **`wf : KBytes → Bool` (validity):** every internal `node n l r` satisfies `n = l.len + r.len`.
  Operations defined purely via `toList` (`++`, `toByteArray`) respect `KBytes.Equiv` (`a ≈ b`,
  meaning `a.toList = b.toList`) unconditionally (`append_congr`, `toByteArray_eq_iff`). Operations
  that consult cached lengths (`len`, `read`, `readLE`, `get?`, `slice`, `canon`, `write`,
  `ropeWrite`) require `wf = true` (`len_eq_of_equiv`, `readLE_congr`, `slice_congr`,
  `write_congr`).
  - **Counterexample on `main`:** `node 5 (leaf 1 1) (leaf 1 2) ≈ leaf 2 0x0201` holds (same bytes),
    yet their `.len` values disagree (`5 ≠ 2`), witnessed in
    [`Silmaril/Prelude/Bytes/Equiv/Thms.lean`](../../Silmaril/Prelude/Bytes/Equiv/Thms.lean).
- **`leafBound c : KBytes → Bool` (performance):** every leaf holds at most `c` bytes so kernel
  GMP arithmetic stays bounded per leaf. `KBytes.write` preserves `leafBound c` and tree shape
  while sharing untouched subtrees; `KBytes.ropeWrite` produces equivalent bytes
  (`ropeWrite_equiv_write`) but adds nodes and new leaves on every write.
- **`normal : KBytes → Bool` (leaf uniqueness):** every `leaf n v` satisfies `v < 256 ^ n` (no
  ignored high digits; `leaf 1 0x0101 ≈ leaf 1 1`). Preserved by `write`.
- **Canonical equality (`≈`) vs. structural equality (`=` / `beq`):** distinct trees can hold the
  same bytes (`leaf 2 0x0201 ≈ node 2 (leaf 1 1) (leaf 1 2)` while `≠`). `KBytes.beq` is sound for
  all trees (`toList_eq_of_beq`), and complete on canonical trees (`canon_eq_iff_toList_eq`:
  `a.canon c = b.canon c ↔ a.toList = b.toList` for well-formed `a`, `b`). For arbitrary well-formed
  shapes, `sameBytes w` checks window-by-window (`equiv_of_sameBytes`).
- **Write truncation & framing:** `write` stores `v % 256 ^ w` (`splice_mod`, `readLE_write_self`),
  leaves disjoint windows unchanged (`readLE_write_disjoint`), and two writes on a shared base agree
  outside both windows (`get?_write_shared`).

### 4.2 Bounds and checked slicing (never silently clamp)

Silmaril's convention across byte slices and spans is **half-open bounds with explicit `Option`
failure** — out-of-range or reversed bounds return `none` instead of silently clamping:

- `Formats.Bytes.slice? bytes start stop` (`stop : Option Nat`, where `none` means `bytes.length`):
  succeeds iff `start ≤ stop.getD bytes.length ∧ stop.getD bytes.length ≤ bytes.length`
  (`Bytes.slice?_eq_some_iff`, `Bytes.length_of_slice?`).
- `Span.ofBounds start stop`: returns `none` iff `stop < start`
  (`Span.ofBounds_eq_none_iff`). Empty spans `[p, p)` fit at `p ≤ limit` (`Fits`).
- `Span.erase` / `reconstruct` round-trip exactly under `Within` / `Fits`
  (`reconstruct_erase`, `erase_reconstruct` in
  [`Silmaril/Prelude/Span/Thms.lean`](../../Silmaril/Prelude/Span/Thms.lean)).
- `KBytes.sliceSpan?` checks `span.Fits source.len` and preserves `wf` (`sliceSpan?_spec` in
  [`Silmaril/Prelude/Span/KBytes/Thms.lean`](../../Silmaril/Prelude/Span/KBytes/Thms.lean)).
  Unchecked `KBytes.slice`, `KBytes.read`, `KBytes.write`, and `KBytes.ropeWrite` carry explicit
  `off + w ≤ t.len` hypotheses in their theorems; prefer `readLE`, `sliceSpan?`, `writeLE?`, and
  `ropeWriteLE?` at untrusted boundaries.
- `Bytes.append_inj` / `Bytes.append_inj'`: concatenation is injective only once one head (or tail)
  length is agreed.

### 4.3 Two `BytesLike` classes — keep their contracts distinct

Merged `main` intentionally has **two** classes named `BytesLike` in different namespaces:

1. **`Silmaril.BytesLike`** ([`Silmaril/Prelude/Bytes/Like.lean`](../../Silmaril/Prelude/Bytes/Like.lean)):
   relational `denote : α → List UInt8 → Prop`, allowing nonrepresentable values. For raw `KBytes`,
   `BytesLike.denote t bs ↔ t.wf = true ∧ t.toList = bs`, so malformed trees have no spelling
   (`KBytes.not_total`, `PartialEncoder KBytes`). The well-formed subtype
   `{t : KBytes // t.wf = true}` carries total `BytesToList`. Its induced `BytesLike.setoid` is a
   **named definition, never a global `Setoid` instance**, so it does not shadow `KBytes.instSetoid`;
   similarly, `Tokenization.toBytesLike R`
   ([`Silmaril/Formats/Tokenization/BytesLike.lean`](../../Silmaril/Formats/Tokenization/BytesLike.lean))
   is a named adapter brought into scope with `local instance` / `letI`. Downstream consumers such as
   `Vocabulary.Compiled.lookupBytesLike?`
   ([`Silmaril/Formats/Tokenization/Vocabulary/Thms.lean`](../../Silmaril/Formats/Tokenization/Vocabulary/Thms.lean),
   `lookupBytesLike?_eq`) explicitly require `[BytesLike α] [BytesLike.BytesToList α] [BytesLike.Functional α]`.
2. **`Silmaril.Formats.Accept.BytesLike`** ([`Silmaril/Formats/Accept/Defs.lean`](../../Silmaril/Formats/Accept/Defs.lean)):
   total `toBytes : β → List UInt8` for byte-language membership (`b ∈ᴮ L`). Here `KBytes` maps
   directly to `KBytes.toList` (which ignores cached node lengths).

Do not conflate the two: use `Silmaril.BytesLike` when representation validity (`wf`), partial
encoding, or quotient equivalence (`BytesLike.Equiv`) matters; use `Formats.Accept.BytesLike` for
`ByteLang` membership.

### 4.4 Byte offsets vs. Unicode scalar offsets and UTF-8 boundaries

Never mix byte indices, Unicode scalar (`Char`) indices, and UTF-16 code-unit indices in the same
coordinate space without an explicit transport theorem:

- **UTF-8 validity and core bridge**
  ([`Silmaril/Formats/Utf8/Thms.lean`](../../Silmaril/Formats/Utf8/Thms.lean)):
  `Utf8.language` transcribes Unicode Table 3-7 / RFC 3629 (rejecting overlongs, encoded surrogates
  `ED A0..BF`, values `> U+10FFFF`, truncated sequences, and stray continuations; BOM `EF BB BF` is
  valid `U+FEFF` and not stripped). It agrees exactly with Lean core: `isValidUTF8_iff`,
  `validateUTF8_iff`, `fromUTF8?_isSome_iff`, `toUTF8_isWellFormed`, and `encode_injective`.
- **Splitting at UTF-8 boundaries:** `Utf8.encode_eq_append` proves that splitting `encode cs = a ++ b`
  splits `cs = c₁ ++ c₂` **provided both `a` and `b` are `Utf8.IsWellFormed`**. Similarly,
  `Utf8.encode_mem_mul` lifts byte regular-expression concatenation to character splits only when
  both sub-expressions satisfy `Utf8.Good` (all matched words are well-formed UTF-8). An arbitrary
  byte slice `[start, stop)` inside valid UTF-8 need *not* land on scalar boundaries.
- **Coordinate units across Silmaril scanners and text views:**
  - `KLBytes` / `KWBytes` ([`Silmaril/Prelude/KLBytes/Defs.lean`](../../Silmaril/Prelude/KLBytes/Defs.lean)):
    zero-based **raw byte** boundaries `[0, byteCount]`; `lineCount = lfCount + 1` (unlike `wc -l`,
    which reports `lfCount`).
  - `JsonWire.Span` ([`Silmaril/Formats/JsonWire/Concrete/Defs.lean`](../../Silmaril/Formats/JsonWire/Concrete/Defs.lean)):
    half-open **UTF-8 byte** spans over `Formats.Bytes`, while decoded JSON strings use
    `JsonWire.Units := List UInt16` so RFC 8259 lone surrogate escapes survive (`scalarUnicode` /
    `unitsChars?` reject unpaired surrogates on demand).
  - `Tokenization.Literal.Scanner.locate`
    ([`Silmaril/Formats/Tokenization/Literal/Scanner/Defs.lean`](../../Silmaril/Formats/Tokenization/Literal/Scanner/Defs.lean),
    [`Thms.lean`](../../Silmaril/Formats/Tokenization/Literal/Scanner/Thms.lean)): produces
    **Unicode scalar indices** on `scanChars` / `scanString`, and **UTF-8 byte indices** on
    `scanBytes` (`scanBytes_lower`, `scanBytes_invalid`).
- **Avoid truncating `Char → UInt8` casts:** `Tokenization.LispDemo`
  ([`Silmaril/Formats/Tokenization/LispDemo/Thms.lean`](../../Silmaril/Formats/Tokenization/LispDemo/Thms.lean))
  proves that `UInt8.ofNat c.toNat` (`lowByte`) is injective only on `Latin1` (`c.toNat < 256` —
  code points `65` and `321` collide), and diverges from UTF-8 on `128..255`. For ASCII-only text,
  use `Silmaril.Formats.Ascii.Checked` (`ofByte?`/`ofChar?`/`ofNat?` reject `≥ 0x80` rather than
  truncating; see [`docs/formats/ascii-checked.md`](../formats/ascii-checked.md)).

## 5. Worked patterns and verification

### Grounded patterns on `main`

- **Kernel bytes from a file and canonical equality:** see
  [`Silmaril/Prelude/Bytes/KernelExamples.lean`](../../Silmaril/Prelude/Bytes/KernelExamples.lean),
  [`Silmaril/Prelude/Bytes/EquivExamples.lean`](../../Silmaril/Prelude/Bytes/EquivExamples.lean), and
  [`Silmaril/Prelude/Bytes/WriteExamples.lean`](../../Silmaril/Prelude/Bytes/WriteExamples.lean).
- **Checked ASCII carrier and UTF-8 coherence:** see
  [`Silmaril/Formats/Ascii/Checked/Examples.lean`](../../Silmaril/Formats/Ascii/Checked/Examples.lean).
- **Measured binary text (`KLBytes`/`KWBytes`):** see
  [`Silmaril/Prelude/KLBytes/Tests.lean`](../../Silmaril/Prelude/KLBytes/Tests.lean) and
  [`Silmaril/Prelude/KWBytes/Tests.lean`](../../Silmaril/Prelude/KWBytes/Tests.lean).
- **Local opt-in `BytesLike` adapter (never a global instance):** from
  [`Silmaril/Formats/Tokenization/BytesLike.lean`](../../Silmaril/Formats/Tokenization/BytesLike.lean):

```lean
-- Bring a non-global BytesLike / Setoid adapter into scope explicitly:
local instance : Setoid KBytes := BytesLike.setoid KBytes
-- or inside a tactic / term block for a token family R:
letI : BytesLike Seq := Silmaril.Formats.Tokenization.toBytesLike R
```

*(Provenance: syntax pattern taken directly from the module docstrings of
`Silmaril/Prelude/Bytes/Like.lean` and `Silmaril/Formats/Tokenization/BytesLike.lean` on `main`.)*

### Verification commands

Check the cited headers, laws, and standalone example suites with the pinned toolchain (using
`+Module` targeting for individual modules):

```sh
lake build --wfail \
  +Silmaril.Prelude.Bytes.Thms \
  +Silmaril.Prelude.Bytes.Equiv.Thms \
  +Silmaril.Prelude.Bytes.Write.Thms \
  +Silmaril.Prelude.Bytes.Like \
  +Silmaril.Prelude.Bytes.KernelExamples \
  +Silmaril.Prelude.Bytes.EquivExamples \
  +Silmaril.Prelude.Bytes.WriteExamples \
  +Silmaril.Prelude.KLBytes.Tests \
  +Silmaril.Prelude.KWBytes.Tests \
  +Silmaril.Prelude.Span.Thms \
  +Silmaril.Prelude.Span.KBytes.Thms \
  +Silmaril.Formats.Bytes \
  +Silmaril.Formats.Utf8.Thms \
  +Silmaril.Formats.Utf16.Thms \
  +Silmaril.Formats.Ascii.Checked.Examples
```

## 6. Gaps and open proposals

- **Gap — no zero-copy `ByteArray` slice carrier in `Prelude`:** `Formats.Bytes.slice?` and
  `ByteParse.bytes` copy the extracted bytes into a new `ByteArray`. Zero-copy slicing currently
  exists either via `KBytes.slice` (subtree sharing) or by threading `(bs : ByteArray) (start stop : Nat)`
  explicitly (as in `ByteParse.span` and `JsonWire.Span`).
- **Gap — no generic UTF-8 byte-offset ↔ Unicode scalar-offset index map in `Prelude`:** `Utf8`
  proves boundary-splitting laws (`encode_eq_append`) and `Literal.Scanner.scanBytes_lower` aligns
  scalar scans with UTF-8 byte scans, but there is no standalone line/column/UTF-16/UTF-8 position
  converter in `Silmaril/Prelude/`.
- **Gap — two separate `BytesLike` classes:** `Silmaril.BytesLike` (relational, partial for raw
  `KBytes`) and `Silmaril.Formats.Accept.BytesLike` (total projection to `List UInt8`) are not
  unified. **Proposal:** any future bridge should keep the partiality of raw `KBytes` explicit
  (bridging via `{t : KBytes // t.wf = true}` or `BytesToList`) rather than making raw `KBytes`
  silently total in `Silmaril.BytesLike`.
