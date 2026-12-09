module

public import Silmaril.Prelude.Sector.Digits.Defs
public import Silmaril.Prelude.Bytes.Digits.Thms
public import Init.Data.Vector.Basic
public import Init.Data.BitVec.Basic
public import Silmaril.Prelude.PackedNat.Bytes.Defs

/-! # Cache lines: exactly 64 bytes as a bounded natural number

`CacheLine` is a first-class 64-byte **value**, as `Silmaril.Sector` is a 512-byte value: one
natural number `val < 2 ^ 512`. It is the size of an x86 cache line and of an AVX-512 register;
it is meant for modeling such data. The name is a **width**: nothing here says anything about
alignment or placement in memory, and nothing here is specific to any one algorithm.

Byte `i` is the base-256 digit `i` of `val` (`Base256.digit`): the representation is
**little-endian**, so byte `0` is the least significant byte and the first byte of `toListLE`.
Lane `i` of width `w` is bits `[w i, w i + w)`; lane `0` is the least significant.

## Constructors

| name | input | behaviour on an out-of-range value |
|---|---|---|
| `CacheLine.mk` / `ofNatLt` | `n` with a proof `n < 2 ^ 512` | impossible (the proof is required) |
| `ofNat?` | any `n` | **checked**: `none` |
| `ofNatWrap` | any `n` | **wrapping**: `n % 2 ^ 512` |
| `ofBytesLE` | `Vector UInt8 64` | total |
| `ofListLE?` | `List UInt8` | **checked** on the length: `none` unless it is 64 |
| `ofHalves` | two `BitVec 256`, low half first | total |
| `ofBitVec` | `BitVec 512` | total |
| `ofLanes W f` | one `BitVec W.bits` per lane | total |

## Views and lanes

* Bytes: `toListLE`, `toBytesLE` (byte `0` first), `getByte`.
* `toBitVec` (and `ofBitVec`): the same value as a `BitVec 512`.
* Lanes of any width dividing 512 (`LaneWidth`: the width with `0 < bits` and `bits ∣ 512`;
  `LaneWidth.b8 … b256` are the usual ones): `getLane W l i`, `setLane W l i x` (constant number
  of `Nat` operations each), `ofLanes`, `mapLanes`, `zipLanes`. `halves`/`ofHalves` are the
  256-bit lanes.

## Operations on the whole value

`&&&`, `|||`, `^^^`, `~~~`, `<<<`, `>>>` and wrapping `+`, `-`, `*`, unary `-` act on the whole
512-bit value: each agrees with the same `BitVec 512` operation (`toBitVec_add`, …).
**Arithmetic carries across lane boundaries.** Per-lane arithmetic (no carry between lanes) is
`laneAdd W`, `laneSub W`, `laneMul W`, defined lane by lane with `zipLanes`; the bitwise
operations act the same either way (`getLane_and`, …).

## Relation to `PackedNat`

`Packed512 = PackedNat 512` (`Silmaril.Prelude.PackedNat`) is the canonical generic bounded
512-bit natural; `CacheLine` is the same value (`val < 2 ^ 512`) with the cache-line API above
(lanes by `LaneWidth`, the `BitVec 512` operation laws). `toPacked` and `ofPacked` keep `val`
and are mutually inverse; `toListLE_toPacked` says the bytes agree. Generic width-indexed code
should use `PackedNat`.

Laws are in `Silmaril.Prelude.CacheLine.Thms`.
-/

set_option exponentiation.threshold 512

@[expose] public section

namespace Silmaril

/-- A cache line: exactly 64 bytes, as the little-endian natural number `val < 2 ^ 512`. -/
structure CacheLine where
  /-- The little-endian value of the 64 bytes. -/
  val : Nat
  /-- Every 64-byte value is below `2 ^ 512 = 256 ^ 64`. -/
  isLt : val < 2 ^ 512
  deriving DecidableEq

namespace CacheLine

/-- The number of bytes in a cache line. -/
abbrev size : Nat := 64

/-- The number of bits in a cache line, `8 * size`. -/
abbrev bits : Nat := 512

/-- Two 256-bit halves fit in 512 bits. -/
theorem halves_lt {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a + 2 ^ 256 * b < 2 ^ 512 := by
  have h1 : a + 2 ^ 256 * b < 2 ^ 256 * (b + 1) := by
    rw [Nat.mul_succ, Nat.add_comm (2 ^ 256 * b)]; exact Nat.add_lt_add_right ha _
  have h2 : 2 ^ 256 * (b + 1) ≤ 2 ^ 256 * 2 ^ 256 := Nat.mul_le_mul_left _ hb
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_of_eq (by rw [← Nat.pow_add])))

/-! ## Constructors -/

/-- The cache line of a value known to be in range. -/
def ofNatLt (n : Nat) (h : n < 2 ^ 512) : CacheLine := ⟨n, h⟩

/-- The all-zero cache line. -/
def zero : CacheLine := ⟨0, Nat.two_pow_pos 512⟩

instance : Inhabited CacheLine := ⟨zero⟩

/-- **Checked**: the cache line of `n`, or `none` when `n ≥ 2 ^ 512`. -/
def ofNat? (n : Nat) : Option CacheLine :=
  if h : n < 2 ^ 512 then some ⟨n, h⟩ else none

/-- **Wrapping**: the cache line of `n % 2 ^ 512` (the low 64 bytes of `n`). -/
def ofNatWrap (n : Nat) : CacheLine := ⟨n % 2 ^ 512, Nat.mod_lt _ (Nat.two_pow_pos 512)⟩

/-! ## Bytes -/

/-- The 64 bytes, least significant first (byte `0` first). -/
def toListLE (l : CacheLine) : List UInt8 := KBytes.unpack 64 l.val

/-- The 64 bytes, least significant first (byte `0` first). -/
def toBytesLE (l : CacheLine) : Vector UInt8 64 :=
  ⟨(toListLE l).toArray, by simp [toListLE, KBytes.length_unpack]⟩

/-- The cache line whose little-endian bytes are `v` (`v[0]` least significant). Total: every
64-byte vector is below `256 ^ 64`, so the wrap never changes it. -/
def ofBytesLE (v : Vector UInt8 64) : CacheLine := ofNatWrap (KBytes.leVal v.toList)

/-- **Checked** on the length: the cache line with little-endian bytes `bs`, or `none` unless
`bs.length = 64`. -/
def ofListLE? (bs : List UInt8) : Option CacheLine :=
  if h : bs.length = 64 then some (ofBytesLE ⟨bs.toArray, by simpa using h⟩) else none

/-- Byte `i` (byte `0` least significant): digit `i` of `val` in base 256. -/
def getByte (l : CacheLine) (i : Fin 64) : UInt8 := Base256.digit l.val i.val

/-! ## Halves and bit vectors -/

/-- Pack two 256-bit halves, low half first: `lo.toNat + 2 ^ 256 * hi.toNat`. Bytes `0 … 31` are
the little-endian bytes of `lo`, bytes `32 … 63` those of `hi`. -/
def ofHalves (lo hi : BitVec 256) : CacheLine :=
  ⟨lo.toNat + 2 ^ 256 * hi.toNat, halves_lt lo.isLt hi.isLt⟩

/-- The two 256-bit halves, low half first (the inverse of `ofHalves`). -/
def halves (l : CacheLine) : BitVec 256 × BitVec 256 :=
  (BitVec.ofNat 256 l.val, BitVec.ofNat 256 (l.val / 2 ^ 256))

/-- The value as a 512-bit vector. -/
def toBitVec (l : CacheLine) : BitVec 512 := BitVec.ofNatLT l.val l.isLt

/-- The cache line of a 512-bit vector. -/
def ofBitVec (b : BitVec 512) : CacheLine := ⟨b.toNat, b.isLt⟩

/-! ## Lanes -/

/-- A lane width: `bits` divides 512, so a cache line is exactly `512 / bits` lanes. -/
structure LaneWidth where
  /-- Bits per lane. -/
  bits : Nat
  pos : 0 < bits
  dvd : bits ∣ 512

namespace LaneWidth

/-- The number of lanes: `512 / bits`. -/
def count (W : LaneWidth) : Nat := 512 / W.bits

def b8 : LaneWidth := ⟨8, by decide, ⟨64, rfl⟩⟩
def b16 : LaneWidth := ⟨16, by decide, ⟨32, rfl⟩⟩
def b32 : LaneWidth := ⟨32, by decide, ⟨16, rfl⟩⟩
def b64 : LaneWidth := ⟨64, by decide, ⟨8, rfl⟩⟩
def b128 : LaneWidth := ⟨128, by decide, ⟨4, rfl⟩⟩
def b256 : LaneWidth := ⟨256, by decide, ⟨2, rfl⟩⟩

end LaneWidth

/-- Lane `i` of width `W`: bits `[W.bits * i, W.bits * i + W.bits)`. -/
def getLane (W : LaneWidth) (l : CacheLine) (i : Fin W.count) : BitVec W.bits :=
  BitVec.ofNat W.bits (Nat.shiftRight l.val (Nat.mul W.bits i.val))

/-- `l` with lane `i` replaced by `x`; every other bit is unchanged. One `xor` with the shifted
difference of the old and new lane. -/
def setLane (W : LaneWidth) (l : CacheLine) (i : Fin W.count) (x : BitVec W.bits) : CacheLine :=
  let s := Nat.mul W.bits i.val
  ofNatWrap (Nat.xor l.val (Nat.shiftLeft (Nat.xor
    (Nat.land (Nat.shiftRight l.val s) (Nat.sub (2 ^ W.bits) 1)) x.toNat) s))

/-- `Σ_{i<n} (f i % 2^w) * 2^(w i)`: values in consecutive `w`-bit fields. -/
def packFields (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => packFields w n f + 2 ^ (w * n) * (f n % 2 ^ w)

/-- The cache line with lane `i` equal to `f i`. -/
def ofLanes (W : LaneWidth) (f : Fin W.count → BitVec W.bits) : CacheLine :=
  ofNatWrap (packFields W.bits W.count fun i => if h : i < W.count then (f ⟨i, h⟩).toNat else 0)

/-- Apply `g` to every lane. -/
def mapLanes (W : LaneWidth) (g : BitVec W.bits → BitVec W.bits) (l : CacheLine) : CacheLine :=
  ofLanes W fun i => g (getLane W l i)

/-- Combine corresponding lanes with `g`. -/
def zipLanes (W : LaneWidth) (g : BitVec W.bits → BitVec W.bits → BitVec W.bits)
    (a b : CacheLine) : CacheLine :=
  ofLanes W fun i => g (getLane W a i) (getLane W b i)

/-- Lane-wise wrapping addition: no carry between lanes. -/
def laneAdd (W : LaneWidth) : CacheLine → CacheLine → CacheLine := zipLanes W (· + ·)

/-- Lane-wise wrapping subtraction: no borrow between lanes. -/
def laneSub (W : LaneWidth) : CacheLine → CacheLine → CacheLine := zipLanes W (· - ·)

/-- Lane-wise wrapping multiplication (low half of each lane product). -/
def laneMul (W : LaneWidth) : CacheLine → CacheLine → CacheLine := zipLanes W (· * ·)

/-! ## Operations on the whole value

Each agrees with the same `BitVec 512` operation. Arithmetic wraps modulo `2 ^ 512` and carries
across every lane boundary. -/

instance : AndOp CacheLine := ⟨fun a b => ⟨Nat.land a.val b.val, Nat.and_lt_two_pow _ b.isLt⟩⟩
instance : OrOp CacheLine := ⟨fun a b => ⟨Nat.lor a.val b.val, Nat.or_lt_two_pow a.isLt b.isLt⟩⟩
instance : XorOp CacheLine := ⟨fun a b => ⟨Nat.xor a.val b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩⟩
instance : Complement CacheLine := ⟨fun a => ⟨2 ^ 512 - 1 - a.val, by have := a.isLt; omega⟩⟩
instance : HShiftLeft CacheLine Nat CacheLine := ⟨fun a n => ofNatWrap (Nat.shiftLeft a.val n)⟩
instance : HShiftRight CacheLine Nat CacheLine :=
  ⟨fun a n => ⟨Nat.shiftRight a.val n, Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a.isLt⟩⟩
instance : Add CacheLine := ⟨fun a b => ofNatWrap (Nat.add a.val b.val)⟩
instance : Sub CacheLine := ⟨fun a b => ofNatWrap (Nat.add (Nat.sub (2 ^ 512) b.val) a.val)⟩
instance : Mul CacheLine := ⟨fun a b => ofNatWrap (Nat.mul a.val b.val)⟩
instance : Neg CacheLine := ⟨fun a => ofNatWrap (Nat.sub (2 ^ 512) a.val)⟩

/-! ## `Packed512` -/

/-- The same value as the canonical bounded 512-bit natural. -/
def toPacked (l : CacheLine) : Packed512 := ⟨l.val, l.isLt⟩

/-- The cache line of a `Packed512` (same value). -/
def ofPacked (x : Packed512) : CacheLine := ⟨x.val, x.isLt⟩

/-! ## Order -/

instance : LE CacheLine := ⟨fun s t => s.val ≤ t.val⟩
instance : LT CacheLine := ⟨fun s t => s.val < t.val⟩
instance (s t : CacheLine) : Decidable (s ≤ t) := inferInstanceAs (Decidable (s.val ≤ t.val))
instance (s t : CacheLine) : Decidable (s < t) := inferInstanceAs (Decidable (s.val < t.val))

end CacheLine

end Silmaril
