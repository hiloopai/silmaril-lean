module

public import Silmaril.Prelude.PackedNat.Defs

/-! # Small widths: native words and the split/join ladder

Below 128 bits the canonical types are Lean's native words, not new names:

| bits | type | conversions with `PackedNat` |
|---:|---|---|
| 64 | `UInt64` | `ofUInt64`, `toUInt64` |
| 32 | `UInt32` | `ofUInt32`, `toUInt32` |
| 16 | `UInt16` | `ofUInt16`, `toUInt16` |
| 8 | `UInt8` (a byte limb) | `ofUInt8`, `toUInt8` |
| 4, 2 | `PackedNat 4`, `PackedNat 2` | (no native type) |
| 1 | `Bool` | `ofBool`, `toBool` |

The ladder splits each width into two halves and joins them back, **little-endian**: the first
component of every pair is the low half.

| split | join |
|---|---|
| `Packed128.toU64s : Packed128 → UInt64 × UInt64` | `Packed128.ofU64s` |
| `splitU64 : UInt64 → UInt32 × UInt32` | `joinU32` |
| `splitU32 : UInt32 → UInt16 × UInt16` | `joinU16` |
| `splitU16 : UInt16 → UInt8 × UInt8` | `joinU8` |
| `splitU8 : UInt8 → PackedNat 4 × PackedNat 4` | `joinU4` |
| `split 2 2 : PackedNat 4 → PackedNat 2 × PackedNat 2` | `join` |
| `splitU2 : PackedNat 2 → Bool × Bool` | `joinU1` |

Every rung is the generic `PackedNat.split`/`join` between conversions, so its laws
(`Silmaril.Prelude.PackedNat.Words.Thms`) follow from `split_join` and `join_split`. Asymmetric
splits (for example `64 + 32 + 16 + 8 + 8` bits of a `Packed128`) use `split`/`join` directly;
`Silmaril.Prelude.PackedNat.Examples` reassembles one.

These definitions are for the kernel and for proofs. Compiled code that only moves native words
should use `UInt64` shifts directly; these go through `Nat`.
-/

@[expose] public section

namespace Silmaril

namespace PackedNat

/-! ## Native words -/

/-- A byte as an 8-bit packed number. -/
def ofUInt8 (u : UInt8) : PackedNat 8 := ⟨u.toNat, u.toNat_lt⟩
/-- An 8-bit packed number as a byte. -/
def toUInt8 (x : PackedNat 8) : UInt8 := UInt8.ofNatLT x.val x.isLt
/-- A `UInt16` as a 16-bit packed number. -/
def ofUInt16 (u : UInt16) : PackedNat 16 := ⟨u.toNat, u.toNat_lt⟩
/-- A 16-bit packed number as a `UInt16`. -/
def toUInt16 (x : PackedNat 16) : UInt16 := UInt16.ofNatLT x.val x.isLt
/-- A `UInt32` as a 32-bit packed number. -/
def ofUInt32 (u : UInt32) : PackedNat 32 := ⟨u.toNat, u.toNat_lt⟩
/-- A 32-bit packed number as a `UInt32`. -/
def toUInt32 (x : PackedNat 32) : UInt32 := UInt32.ofNatLT x.val x.isLt
/-- A `UInt64` as a 64-bit packed number. -/
def ofUInt64 (u : UInt64) : PackedNat 64 := ⟨u.toNat, u.toNat_lt⟩
/-- A 64-bit packed number as a `UInt64`. -/
def toUInt64 (x : PackedNat 64) : UInt64 := UInt64.ofNatLT x.val x.isLt
/-- A bit as a 1-bit packed number (`true` is `1`). -/
def ofBool (b : Bool) : PackedNat 1 := ⟨b.toNat, Bool.toNat_lt b⟩
/-- A 1-bit packed number as a bit. -/
def toBool (x : PackedNat 1) : Bool := Nat.testBit x.val 0

/-! ## The ladder -/

/-- The low and high 32 bits. -/
def splitU64 (u : UInt64) : UInt32 × UInt32 :=
  (toUInt32 (low 32 32 (ofUInt64 u)), toUInt32 (high 32 32 (ofUInt64 u)))
/-- `lo` in the low 32 bits, `hi` above. -/
def joinU32 (lo hi : UInt32) : UInt64 := toUInt64 (join (ofUInt32 lo) (ofUInt32 hi))

/-- The low and high 16 bits. -/
def splitU32 (u : UInt32) : UInt16 × UInt16 :=
  (toUInt16 (low 16 16 (ofUInt32 u)), toUInt16 (high 16 16 (ofUInt32 u)))
/-- `lo` in the low 16 bits, `hi` above. -/
def joinU16 (lo hi : UInt16) : UInt32 := toUInt32 (join (ofUInt16 lo) (ofUInt16 hi))

/-- The low and high bytes. -/
def splitU16 (u : UInt16) : UInt8 × UInt8 :=
  (toUInt8 (low 8 8 (ofUInt16 u)), toUInt8 (high 8 8 (ofUInt16 u)))
/-- `lo` in the low byte, `hi` above. -/
def joinU8 (lo hi : UInt8) : UInt16 := toUInt16 (join (ofUInt8 lo) (ofUInt8 hi))

/-- The low and high nibbles. -/
def splitU8 (u : UInt8) : PackedNat 4 × PackedNat 4 := split 4 4 (ofUInt8 u)
/-- `lo` in the low nibble, `hi` above. -/
def joinU4 (lo hi : PackedNat 4) : UInt8 := toUInt8 (join lo hi)

/-- The low and high bits. -/
def splitU2 (x : PackedNat 2) : Bool × Bool := (toBool (low 1 1 x), toBool (high 1 1 x))
/-- `lo` in bit 0, `hi` in bit 1. -/
def joinU1 (lo hi : Bool) : PackedNat 2 := join (ofBool lo) (ofBool hi)

end PackedNat

/-- The low and high 64 bits. -/
def Packed128.toU64s (x : Packed128) : UInt64 × UInt64 :=
  (PackedNat.toUInt64 (PackedNat.low 64 64 x), PackedNat.toUInt64 (PackedNat.high 64 64 x))

/-- `lo` in the low 64 bits, `hi` above. -/
def Packed128.ofU64s (lo hi : UInt64) : Packed128 :=
  PackedNat.join (PackedNat.ofUInt64 lo) (PackedNat.ofUInt64 hi)

end Silmaril
