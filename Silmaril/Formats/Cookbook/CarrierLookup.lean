module

public import Silmaril.Formats.Bytes
public import Silmaril.Formats.Ascii.Checked.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Thms

/-!
# Cookbook Recipe 5: Explicit Carrier Conversions into Typed Trie / Tiktoken Lookup

`Compiled.lookupBytesLike?` accepts carriers with `Silmaril.BytesLike` + `BytesToList`
(`List UInt8`, `ByteArray`, `{t : KBytes // t.wf = true}`), not `Silmaril.Formats.Bytes`
or `Silmaril.Formats.Ascii.Checked.Text`.

Rather than adding global instances or coercions, convert explicitly at the call site:
- `Silmaril.Formats.Bytes.toList` (allocates a `List UInt8` from `b.data.data`; no byte validation)
- `Silmaril.Formats.Ascii.Checked.Text.toBytes` (allocates a `List UInt8` via `s.value.toList.map`;
  7-bit ASCII was already validated at `Text` construction)

Qualify `Silmaril.Formats.Bytes` when `Silmaril.Formats.Tokenization.Bytes` (`List UInt8`)
is also open to avoid the unqualified `Bytes` name collision.

Run:
```sh
lake build --wfail +Silmaril.Formats.Cookbook.CarrierLookup
```
-/

namespace Silmaril.Formats.Cookbook.CarrierLookup

-- Qualify `Silmaril.Formats.Bytes` explicitly so it never collides with
-- `Silmaril.Formats.Tokenization.Bytes` (`List UInt8`).
open Silmaril.Formats.Ascii.Checked (Text)
open Silmaril.Formats.Tokenization.Vocabulary (Compiled)
open Silmaril.Formats.Tokenization.Vocabulary.Tiktoken (cl100kParent cl100kRestriction)

private def cl100kHeId : cl100kParent.Id := (cl100kParent.create? 383).get (by decide)

/-! ## 1. `Silmaril.Formats.Bytes.toList` -> vocabulary lookup -/

private def heBytes : Silmaril.Formats.Bytes := Silmaril.Formats.Bytes.ofList [0x68, 0x65]
private def euroBytes : Silmaril.Formats.Bytes := Silmaril.Formats.Bytes.ofList [0xE2, 0x82, 0xAC]
private def euroLeadBytes : Silmaril.Formats.Bytes := Silmaril.Formats.Bytes.ofList [0xE2, 0x82]
private def eotBytes : Silmaril.Formats.Bytes :=
  Silmaril.Formats.Bytes.ofList "<|endoftext|>".toUTF8.toList

-- Positive: arbitrary byte sequences (ASCII, multi-byte UTF-8, or raw non-UTF-8 fragments)
-- pass directly via `.toList` with no text validation.
example :
    cl100kParent.lookup? .ordinary heBytes.toList = some cl100kHeId ∧
    cl100kParent.lookupNat? .ordinary heBytes.toList = some 383 ∧
    cl100kParent.lookupNat? .ordinary euroBytes.toList = some 15406 ∧
    cl100kParent.lookupNat? .ordinary euroLeadBytes.toList = some 16275 ∧
    cl100kParent.lookupNat? .special eotBytes.toList = some 100257 := by decide +kernel

-- Passing the underlying `ByteArray` (`b.data`) to `lookupBytesLike?` produces the same lookup
-- (both materialize `b.data.data.toList`).
example (b : Silmaril.Formats.Bytes) (k : Silmaril.Formats.Tokenization.Vocabulary.Kind) :
    cl100kParent.lookupBytesLike? k b.data = cl100kParent.lookup? k b.toList :=
  Compiled.lookupBytesLike?_eq cl100kParent k rfl

-- Positive: checked half-open `slice?` copies the subrange into a fresh `Formats.Bytes`
-- before `.toList` lookup (`"he"[0..1)` = `"h"` -> ID 71).
example :
    (heBytes.slice? 0 (some 1)).bind
      (fun part => cl100kParent.lookupNat? .ordinary part.toList) = some 71 := by decide

-- Negative: namespace mismatch, missing keys, and out-of-range/reversed slices return `none`.
example :
    cl100kParent.lookupNat? .ordinary eotBytes.toList = none ∧
    cl100kParent.lookupNat? .special heBytes.toList = none ∧
    cl100kRestriction.lookupNat? .ordinary euroBytes.toList = none ∧
    cl100kParent.lookupNat? .ordinary (Silmaril.Formats.Bytes.ofList [0x78]).toList = none ∧
    (heBytes.slice? 0 (some 3)).bind
      (fun part => cl100kParent.lookupNat? .ordinary part.toList) = none ∧
    (heBytes.slice? 2 (some 1)).bind
      (fun part => cl100kParent.lookupNat? .ordinary part.toList) = none := by decide +kernel

/-! ## 2. `Ascii.Checked.Text.toBytes` -> vocabulary lookup -/

private def heAscii : Text := (Text.ofString? "he").get (by decide)
private def eotAscii : Text := (Text.ofString? "<|endoftext|>").get (by decide)

-- Positive: already-checked 7-bit ASCII text converts via `.toBytes` directly into trie lookup.
example :
    cl100kParent.lookup? .ordinary heAscii.toBytes = some cl100kHeId ∧
    cl100kParent.lookupNat? .ordinary heAscii.toBytes = some 383 ∧
    cl100kParent.lookupNat? .special eotAscii.toBytes = some 100257 ∧
    (Text.ofString? "he").bind
      (fun t => cl100kParent.lookupNat? .ordinary t.toBytes) = some 383 := by decide

-- Public coherence: a hit via `Text.toBytes` decodes back to the exact UTF-8 bytes of `t`.
example {k : Silmaril.Formats.Tokenization.Vocabulary.Kind} {t : Text} {id : cl100kParent.Id}
    (hit : cl100kParent.lookup? k t.toBytes = some id) :
    cl100kParent.decode? k id = some t.toBytes ∧
      t.toString.toUTF8.data.toList = t.toBytes :=
  ⟨Compiled.lookup?_eq_some_iff.mp hit, t.utf8_toString⟩

-- Negative (validation rejection vs. trie miss):
-- 1. Non-ASCII `"€"` and raw bytes `[0xE2, 0x82]` are rejected during `Text` construction
--    BEFORE lookup, even though `cl100kParent` contains both byte keys (`15406` and `16275`).
-- 2. Valid ASCII `"world"` passes `Text.ofString?` and then misses in `cl100kParent`;
--    `eotAscii` passes `Text.ofString?` and misses in the `.ordinary` namespace.
private def euroRaw : Silmaril.Formats.Tokenization.Bytes := [0xE2, 0x82]

example :
    Text.ofString? "€" = none ∧
    Text.ofBytes? euroRaw = none ∧
    (Text.ofString? "€").bind
      (fun t => cl100kParent.lookupNat? .ordinary t.toBytes) = none ∧
    (Text.ofString? "world").isSome = true ∧
    (Text.ofString? "world").bind
      (fun t => cl100kParent.lookupNat? .ordinary t.toBytes) = none ∧
    cl100kParent.lookupNat? .ordinary eotAscii.toBytes = none := by decide

end Silmaril.Formats.Cookbook.CarrierLookup
