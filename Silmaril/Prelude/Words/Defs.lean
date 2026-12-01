module

public import Silmaril.Prelude.Tokens.Thms
import Mathlib.Data.UInt
import Mathlib.Tactic

/-! # Kernel word sequences: `KWord16`, `KWord32`, `KWord64`

A kernel-efficient representation of sequences of 16-, 32-, or 64-bit unsigned integers,
built on top of `KTokens`. Tokens are Lean `UInt16`/`UInt32`/`UInt64` values — not `Nat`
values with silent truncation. Kernel reductions and checked `decide +kernel` proofs work
over these sequences directly.

## Overview
- `KWord16 = KTokens UInt16`, `KWord32 = KTokens UInt32`, `KWord64 = KTokens UInt64`:
  canonical left-balanced binary-tree sequences of words. All `KTokens` operations
  (`size`, `get?`, `push`, `slice`, `++`) apply directly with their existing theorems.
- `KTokens.update i v`: functional update at index `i`. O(n) via list rebuild;
  no tree surgery needed for correctness.
- `Words.WordBytes` typeclass: uniform byte-width and serialization interface.
  Instances for `UInt16` (`byteWidth = 2`), `UInt32` (`byteWidth = 4`),
  `UInt64` (`byteWidth = 8`).
- `Words.ofBytesLE?` / `Words.ofBytesBE?`: **checked** conversion from a byte list.
  Returns `none` when the input length is not a multiple of the word byte-width.
  Never silently drops a tail — misaligned input is an error, not a rounded-down result.
- `Words.ofBytesLEPad` / `Words.ofBytesBEPad`: **padded** conversion. Zero-pads the
  input to the next word boundary. The number of padding bytes is `(bw - len % bw) % bw`.
- `Words.toBytesLE` / `Words.toBytesBE`: word sequence to flat byte list.
  Result length = `size * byteWidth` (always aligned, no padding).
- `Words.byteLength` / `Words.bitLength`: size helpers.

## Endian note
BE and LE share the same generic structure; each word's bytes are individually
byte-reversed between the two formats. `toBytesBE16 w = toBytesBE16 w` is the
result of swapping the two bytes of `toBytesLE16 w`. Roundtrip laws for LE are
proved in `Silmaril.Prelude.Words.Thms`; BE follows by the same arithmetic pattern.

## Note on `#eval` vs `decide +kernel`
`decide +kernel` runs in the Lean proof kernel (certified kernel evaluation).
`#eval` runs compiled code (fast, unverified). The examples in `Tests.lean` use
`decide +kernel` throughout; they certify real kernel reductions.
-/

@[expose] public section

namespace Silmaril

/-! ## Public aliases: explicit word-width type names -/

/-- Canonical left-packed sequence of `UInt16` words.
Values are Lean `UInt16` (mod 2^16), never `Nat` with silent truncation. -/
abbrev KWord16 := KTokens UInt16

/-- Canonical left-packed sequence of `UInt32` words.
Values are Lean `UInt32` (mod 2^32), never `Nat` with silent truncation. -/
abbrev KWord32 := KTokens UInt32

/-- Canonical left-packed sequence of `UInt64` words.
Values are Lean `UInt64` (mod 2^64), never `Nat` with silent truncation. -/
abbrev KWord64 := KTokens UInt64

namespace Words

/-! ## Reference update (Words-local, O(n) list rebuild)

`KTokens.update` is intentionally **not** added to the shared `KTokens` namespace while
PR #6697 (tree-guided window/splice) is in flight. This `Words`-local version serves as a
reference implementation; a path-copy O(log n) variant will live in `Words.Pack` once the
packed backend is implemented. -/

/-- Replace the word at index `i` with `v`. O(n) via list rebuild; correct for any
canonical sequence. `get? (Words.update t i v) i = some v` when `i < t.size` (Thms). -/
def update {τ : Type*} (tokens : KTokens τ) (i : Nat) (v : τ) : KTokens τ :=
  KTokens.ofList (tokens.toList.set i v)

/-! ## 16-bit byte conversions

The Crypto region (`Silmaril.Crypto.Word`) already provides 32-bit and 64-bit
converters; `Silmaril.Prelude` does not depend on `Crypto`, so the 16-bit converters
below are independent implementations, and the 32/64-bit ones are re-implemented
here for a self-contained Prelude module. -/

/-- Pack two little-endian bytes into a 16-bit word (`b0` is least significant). -/
def ofBytesLE16 (b0 b1 : UInt8) : UInt16 :=
  UInt16.ofNat (b0.toNat + b1.toNat * 256)

/-- Unpack a 16-bit word into two little-endian bytes (`.1` is least significant). -/
def toBytesLE16 (w : UInt16) : UInt8 × UInt8 :=
  (UInt8.ofNat (w.toNat % 256), UInt8.ofNat (w.toNat / 256))

/-- Pack two big-endian bytes into a 16-bit word (`b0` is most significant). -/
def ofBytesBE16 (b0 b1 : UInt8) : UInt16 :=
  UInt16.ofNat (b0.toNat * 256 + b1.toNat)

/-- Unpack a 16-bit word into two big-endian bytes (`.1` is most significant). -/
def toBytesBE16 (w : UInt16) : UInt8 × UInt8 :=
  (UInt8.ofNat (w.toNat / 256), UInt8.ofNat (w.toNat % 256))

/-! ## 32-bit byte conversions -/

/-- Pack four little-endian bytes into a 32-bit word. -/
def ofBytesLE32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 256 ^ 2 + b3.toNat * 256 ^ 3)

/-- Unpack a 32-bit word into four little-endian bytes. -/
def toBytesLE32 (w : UInt32) : UInt8 × UInt8 × UInt8 × UInt8 :=
  let n := w.toNat
  (UInt8.ofNat (n % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 256 ^ 2) % 256),
   UInt8.ofNat (n / 256 ^ 3))

/-- Pack four big-endian bytes into a 32-bit word. -/
def ofBytesBE32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat * 256 ^ 3 + b1.toNat * 256 ^ 2 + b2.toNat * 256 + b3.toNat)

/-- Unpack a 32-bit word into four big-endian bytes. -/
def toBytesBE32 (w : UInt32) : UInt8 × UInt8 × UInt8 × UInt8 :=
  let n := w.toNat
  (UInt8.ofNat (n / 256 ^ 3),
   UInt8.ofNat ((n / 256 ^ 2) % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat (n % 256))

/-! ## 64-bit byte conversions -/

/-- Pack eight little-endian bytes into a 64-bit word. -/
def ofBytesLE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofNat
    (b0.toNat + b1.toNat * 256 + b2.toNat * 256 ^ 2 + b3.toNat * 256 ^ 3
    + b4.toNat * 256 ^ 4 + b5.toNat * 256 ^ 5 + b6.toNat * 256 ^ 6 + b7.toNat * 256 ^ 7)

/-- Unpack a 64-bit word into eight little-endian bytes. -/
def toBytesLE64 (w : UInt64) :
    UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 :=
  let n := w.toNat
  (UInt8.ofNat (n % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 256 ^ 2) % 256),
   UInt8.ofNat ((n / 256 ^ 3) % 256),
   UInt8.ofNat ((n / 256 ^ 4) % 256),
   UInt8.ofNat ((n / 256 ^ 5) % 256),
   UInt8.ofNat ((n / 256 ^ 6) % 256),
   UInt8.ofNat (n / 256 ^ 7))

/-- Pack eight big-endian bytes into a 64-bit word. -/
def ofBytesBE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofNat
    (b0.toNat * 256 ^ 7 + b1.toNat * 256 ^ 6 + b2.toNat * 256 ^ 5 + b3.toNat * 256 ^ 4
    + b4.toNat * 256 ^ 3 + b5.toNat * 256 ^ 2 + b6.toNat * 256 + b7.toNat)

/-- Unpack a 64-bit word into eight big-endian bytes. -/
def toBytesBE64 (w : UInt64) :
    UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 :=
  let n := w.toNat
  (UInt8.ofNat (n / 256 ^ 7),
   UInt8.ofNat ((n / 256 ^ 6) % 256),
   UInt8.ofNat ((n / 256 ^ 5) % 256),
   UInt8.ofNat ((n / 256 ^ 4) % 256),
   UInt8.ofNat ((n / 256 ^ 3) % 256),
   UInt8.ofNat ((n / 256 ^ 2) % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat (n % 256))

/-! ## `WordBytes` typeclass

Uniform byte-serialization interface for a word type. `byteWidth` is the number of
bytes per word. The two functions `ofBytesLE`/`toBytesLE` are the LE direction;
`ofBytesBE`/`toBytesBE` are the BE direction. Each function takes or returns a
`List UInt8` of exactly `byteWidth` bytes per word. When given fewer bytes than
`byteWidth`, the missing bytes are treated as 0 (via `List.getD`). -/
class WordBytes (W : Type) where
  /-- Number of bytes per word (e.g. 2 for `UInt16`). -/
  byteWidth : Nat
  /-- The byte width is positive. -/
  byteWidthPos : 0 < byteWidth
  /-- Convert `byteWidth` LE bytes to a word (treats missing bytes as 0). -/
  ofBytesLE : List UInt8 → W
  /-- Convert a word to exactly `byteWidth` LE bytes. -/
  toBytesLE : W → List UInt8
  /-- Convert `byteWidth` BE bytes to a word. -/
  ofBytesBE : List UInt8 → W
  /-- Convert a word to exactly `byteWidth` BE bytes. -/
  toBytesBE : W → List UInt8

instance : WordBytes UInt16 where
  byteWidth := 2
  byteWidthPos := by norm_num
  ofBytesLE bs := ofBytesLE16 (bs.getD 0 0) (bs.getD 1 0)
  toBytesLE w  := let (b0, b1) := toBytesLE16 w; [b0, b1]
  ofBytesBE bs := ofBytesBE16 (bs.getD 0 0) (bs.getD 1 0)
  toBytesBE w  := let (b0, b1) := toBytesBE16 w; [b0, b1]

instance : WordBytes UInt32 where
  byteWidth := 4
  byteWidthPos := by norm_num
  ofBytesLE bs :=
    ofBytesLE32 (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
  toBytesLE w  :=
    let (b0, b1, b2, b3) := toBytesLE32 w; [b0, b1, b2, b3]
  ofBytesBE bs :=
    ofBytesBE32 (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
  toBytesBE w  :=
    let (b0, b1, b2, b3) := toBytesBE32 w; [b0, b1, b2, b3]

instance : WordBytes UInt64 where
  byteWidth := 8
  byteWidthPos := by norm_num
  ofBytesLE bs :=
    ofBytesLE64 (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
                (bs.getD 4 0) (bs.getD 5 0) (bs.getD 6 0) (bs.getD 7 0)
  toBytesLE w  :=
    let (b0, b1, b2, b3, b4, b5, b6, b7) := toBytesLE64 w;
    [b0, b1, b2, b3, b4, b5, b6, b7]
  ofBytesBE bs :=
    ofBytesBE64 (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
                (bs.getD 4 0) (bs.getD 5 0) (bs.getD 6 0) (bs.getD 7 0)
  toBytesBE w  :=
    let (b0, b1, b2, b3, b4, b5, b6, b7) := toBytesBE64 w;
    [b0, b1, b2, b3, b4, b5, b6, b7]

/-! ## Internal chunking helpers

These are part of the implementation of `ofBytesLE?` and `ofBytesBE?`.
They are exposed (not `private`) so the proof module can reference them.
When `bytes.length % byteWidth ≠ 0`, each call still converts the last short
chunk (using `ofBytesLE`'s zero-padding semantics). The checked conversion
`ofBytesLE?` rejects such inputs before calling these helpers. -/

/-- Convert a byte list to a word list by consuming `byteWidth` bytes at a time
(little-endian). The last chunk is zero-padded if shorter than `byteWidth`. -/
def toWordListLE {W : Type*} [WordBytes W] (bytes : List UInt8) : List W :=
  match bytes with
  | [] => []
  | b :: bs =>
    let bw := WordBytes.byteWidth W
    WordBytes.ofBytesLE ((b :: bs).take bw) :: toWordListLE ((b :: bs).drop bw)
termination_by bytes.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos : 0 < WordBytes.byteWidth W := WordBytes.byteWidthPos
  omega

/-- Convert a byte list to a word list by consuming `byteWidth` bytes at a time
(big-endian). -/
def toWordListBE {W : Type*} [WordBytes W] (bytes : List UInt8) : List W :=
  match bytes with
  | [] => []
  | b :: bs =>
    let bw := WordBytes.byteWidth W
    WordBytes.ofBytesBE ((b :: bs).take bw) :: toWordListBE ((b :: bs).drop bw)
termination_by bytes.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos : 0 < WordBytes.byteWidth W := WordBytes.byteWidthPos
  omega

/-! ## Public byte-conversion API -/

/-- Convert a byte list to a word sequence (little-endian, **checked**).
Returns `none` when `bytes.length % byteWidth ≠ 0`. This ensures the entire
input is consumed: no tail is ever silently dropped. -/
def ofBytesLE? {W : Type*} [WordBytes W] (bytes : List UInt8) : Option (KTokens W) :=
  if bytes.length % WordBytes.byteWidth W = 0
  then some (KTokens.ofList (toWordListLE bytes))
  else none

/-- Convert a byte list to a word sequence (big-endian, **checked**). -/
def ofBytesBE? {W : Type*} [WordBytes W] (bytes : List UInt8) : Option (KTokens W) :=
  if bytes.length % WordBytes.byteWidth W = 0
  then some (KTokens.ofList (toWordListBE bytes))
  else none

/-- Convert a byte list to a word sequence (little-endian, **padded**).
If `bytes.length % byteWidth ≠ 0`, zero-pads with `(byteWidth - bytes.length % byteWidth) % byteWidth`
bytes before conversion. -/
def ofBytesLEPad {W : Type*} [WordBytes W] (bytes : List UInt8) : KTokens W :=
  let bw := WordBytes.byteWidth W
  let pad := (bw - bytes.length % bw) % bw
  KTokens.ofList (toWordListLE (bytes ++ List.replicate pad 0))

/-- Convert a byte list to a word sequence (big-endian, **padded**). -/
def ofBytesBEPad {W : Type*} [WordBytes W] (bytes : List UInt8) : KTokens W :=
  let bw := WordBytes.byteWidth W
  let pad := (bw - bytes.length % bw) % bw
  KTokens.ofList (toWordListBE (bytes ++ List.replicate pad 0))

/-- Convert a word sequence to a flat byte list (little-endian).
The result always has length `words.size * byteWidth` (see `length_toBytesLE`). -/
def toBytesLE {W : Type*} [WordBytes W] (words : KTokens W) : List UInt8 :=
  words.toList.flatMap WordBytes.toBytesLE

/-- Convert a word sequence to a flat byte list (big-endian). -/
def toBytesBE {W : Type*} [WordBytes W] (words : KTokens W) : List UInt8 :=
  words.toList.flatMap WordBytes.toBytesBE

/-- The byte length of a word sequence. Always a multiple of `byteWidth`. -/
def byteLength {W : Type*} [WordBytes W] (words : KTokens W) : Nat :=
  words.size * WordBytes.byteWidth W

/-- The bit length of a word sequence. Always a multiple of `byteWidth * 8`. -/
def bitLength {W : Type*} [WordBytes W] (words : KTokens W) : Nat :=
  byteLength words * 8

end Words

end Silmaril
