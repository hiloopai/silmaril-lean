module

public import Init.Data.BitVec.Basic

/-! # Fixed-width bounded natural numbers (`Silmaril.PackedNat`)

`PackedNat bits` is a natural number `val < 2 ^ bits`, read **little-endian**: bit `i` is
`val.testBit i`, byte `j` is `val / 256 ^ j % 256` and lane `k` of width `w` is
`val / 2 ^ (w * k) % 2 ^ w`. This is the layout of `Silmaril.Sector`, of `Blake3Page.toNat`
and of `BitVec.toNat` (so of `Crypto.Blake3.O256`), and the bridges to them keep `val`
unchanged (`Silmaril.Prelude.PackedNat.Sector.Thms` and `Silmaril.Crypto.Blake3.O256.Packed`).

## Named sizes

| name | bits | bytes |
|---|---:|---:|
| `Packed128` | 128 | 16 |
| `Packed256` | 256 | 32 |
| `Packed512` | 512 | 64 |
| `Packed1024` | 1024 | 128 |
| `Packed2048` | 2048 | 256 |
| `Packed4096` | 4096 | 512 (a `Sector`) |
| `Packed8192` | 8192 | 1024 (a BLAKE3 chunk) |
| `Packed16384` | 16384 | 2048 |
| `Packed32768` | 32768 | 4096 (a storage page) |

These are the public types. Each is an `abbrev` for `PackedNat n`, so the whole API below
applies to it by dot notation (`x.getByte i`, `x.setByte i b`, `x ^^^ y`, `x.toListLE`). The
concrete halves `PackedW.lowHalf`, `highHalf` and `ofHalves` (`PackedW ↔ PackedW/2 × PackedW/2`)
are in `Silmaril.Prelude.PackedNat.Named`, which also explains why these are aliases rather
than nominal wrappers. Other widths use `PackedNat n` directly; no further names are planned.

## Two levels

* **Raw `Nat` operations** (`mask`, `slice`, `setSlice`, `byte`): the executable forms, written
  with the `Nat` primitives by name (`Nat.shiftRight`, `Nat.land`, `Nat.xor`, …) so that the
  kernel runs one GMP operation per call and unfolds no `HShiftRight`/`HAnd` instances. They
  use shifts and masks, never `/`, `%` or `^`; `Silmaril.Prelude.PackedNat.Thms` proves each one
  equal to its division/modulo/power view (`slice_eq : slice v off w = v / 2 ^ off % 2 ^ w`).
* **Bounded operations** on `PackedNat bits`: constructors, `split`/`join`, slice, byte and lane
  reads and updates, bitwise operations and the order. Each one is a raw operation on `val` plus
  a bound proof.

## Constructors

| name | input | out of range |
|---|---|---|
| `⟨n, h⟩` / `ofNatLt` | `n` and `h : n < 2 ^ bits` | impossible |
| `ofNat?` | any `n` | **checked**: `none` |
| `ofNatWrap` | any `n` | **wrapping**: `n % 2 ^ bits` (computed as `n &&& mask bits`) |
| `ofBitVec` | `BitVec bits` | total |
| `join a b` | `PackedNat lo`, `PackedNat hi` | total: a `PackedNat (lo + hi)` |

## Why not `BitVec`

`BitVec bits` is the same data (a `Fin (2 ^ bits)`), and `toBitVec`/`ofBitVec` convert in both
directions without changing the number. `PackedNat` is a separate structure because the kernel
evaluates it faster and because it matches the existing bounded numbers:

* `BitVec`'s operations go through `Fin`, `BitVec.ofNat` (a `%` after `<<<`, `++` and
  `extractLsb'`) and instance chains. In `benchmarks/packed-nat` a `BitVec` byte read costs the
  kernel 80–95 µs and a byte update about 235 µs. `slice` costs 20–30 µs and `setSlice` 25–35 µs,
  at every width from 128 to 65536 bits. These are net of the fixed cost of a check, in one
  sandbox.
* `Sector` (`val < 2 ^ 4096`) and `Blake3Page.toNat` are already structures over a raw `Nat`;
  `PackedNat` keeps exactly that shape, so the bridges are field copies.

## Existing bounded numbers

`PackedNat` generalises what the repository already had at fixed sizes. Where they overlap, they
agree by a theorem rather than being duplicated:

| existing | layout | relation |
|---|---|---|
| `Base256.digit`, `Base256.setDigit` | byte `i` by `/`, `%`, `^` on a raw `Nat` | `byte_eq_digit`, `setSlice_byte` (same values; `byte`/`setSlice` are the shift forms) |
| `Sector` (`val < 2 ^ 4096`) | little-endian | `Sector.toPacked : Sector → Packed4096` keeps `val` |
| `Blake3Page` = `Blake3Chunk` (two sectors) | little-endian halves | `toPacked : → Packed8192` is `join`; value `Blake3Page.toNat` |
| `ChunkPage` (four chunks) | little-endian quarters | `ChunkPage.toPacked : → Packed32768`; chunk `q` is lane `q` |
| `Crypto.Blake3.O256` (`BitVec 256`) | little-endian words | `O256.toPacked : → Packed256` (in `Crypto`) |
| `KBits.Packed` | MSB-first bits inside each octet | a different bit order; not bridged |
| `Crypto.Blake3.Swar.word` | `Nat.mod (Nat.shiftRight x (32 * i)) 4294967296` | the same number as `slice x (32 * i) 32` (`slice_eq`); not restated |

The bridges are in `Silmaril.Prelude.PackedNat.Sector` and
`Silmaril.Crypto.Blake3.O256.Packed`; native words (`UInt8` … `UInt64`, `Bool`) and the
split/join ladder below 128 bits are in `Silmaril.Prelude.PackedNat.Words`; little-endian byte
lists (checked, zero-padded and wrapping) are in `Silmaril.Prelude.PackedNat.Bytes`.

## Elaborating `2 ^ bits`

The bound appears only in proofs. Concrete facts such as `n < 2 ^ 8192` need
`exponentiation.threshold` above the exponent in the elaborator, as for `Sector`; the kernel has
no threshold.
-/

@[expose] public section

namespace Silmaril

/-- A natural number below `2 ^ bits`, read little-endian (bit `i` is `val.testBit i`). -/
structure PackedNat (bits : Nat) where
  /-- The number. -/
  val : Nat
  /-- It fits in `bits` bits. -/
  isLt : val < 2 ^ bits
  deriving DecidableEq

/-- 128 bits (16 bytes). -/
abbrev Packed128 := PackedNat 128
/-- 256 bits (32 bytes): the width of `Crypto.Blake3.O256`. -/
abbrev Packed256 := PackedNat 256
/-- 512 bits (64 bytes): one BLAKE3 block. -/
abbrev Packed512 := PackedNat 512
/-- 1024 bits (128 bytes). -/
abbrev Packed1024 := PackedNat 1024
/-- 2048 bits (256 bytes). -/
abbrev Packed2048 := PackedNat 2048
/-- 4096 bits (512 bytes): the width of a `Sector`. -/
abbrev Packed4096 := PackedNat 4096
/-- 8192 bits (1024 bytes): the width of a BLAKE3 chunk (`Blake3Chunk`). -/
abbrev Packed8192 := PackedNat 8192
/-- 16384 bits (2048 bytes). -/
abbrev Packed16384 := PackedNat 16384
/-- 32768 bits (4096 bytes): the width of a storage page (`ChunkPage`). -/
abbrev Packed32768 := PackedNat 32768

namespace PackedNat

/-! ## Raw operations on `Nat` -/

/-- `2 ^ w - 1`: the low `w` bits set (`mask_eq`). -/
def mask (w : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 w) 1

/-- The `w` bits of `v` from bit `off`: `v / 2 ^ off % 2 ^ w` (`slice_eq`). -/
def slice (v off w : Nat) : Nat := Nat.land (Nat.shiftRight v off) (mask w)

/-- `v` with its `w` bits from bit `off` replaced by the low `w` bits of `y`: it flips exactly
the bits where the old and new slices differ. Its arithmetic view is `setSlice_eq`:
`v % 2 ^ off + 2 ^ off * (y % 2 ^ w + 2 ^ w * (v / 2 ^ (off + w)))`. -/
def setSlice (v off w y : Nat) : Nat :=
  Nat.xor v (Nat.shiftLeft (Nat.land (Nat.xor (Nat.shiftRight v off) y) (mask w)) off)

/-- Byte `i` of `v`: `v / 256 ^ i % 256` (`toNat_byte`), which is `Base256.digit v i`
(`byte_eq_digit`). -/
def byte (v i : Nat) : UInt8 := UInt8.ofNat (Nat.land (Nat.shiftRight v (Nat.mul 8 i)) 255)

/-! ## Constructors -/

variable {bits : Nat}

/-- The value `n`, given `n < 2 ^ bits`. -/
def ofNatLt (n : Nat) (h : n < 2 ^ bits) : PackedNat bits := ⟨n, h⟩

/-- Zero. -/
def zero : PackedNat bits := ⟨0, Nat.two_pow_pos bits⟩

instance : Inhabited (PackedNat bits) := ⟨zero⟩

/-- `0 : PackedNat bits` is `zero` (through core's `Zero.toOfNat0`). -/
instance : Zero (PackedNat bits) := ⟨zero⟩

theorem mask_lt_two_pow (w : Nat) : mask w < 2 ^ w := by
  show 1 <<< w - 1 < 2 ^ w
  rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos

theorem land_mask_lt (n w : Nat) : Nat.land n (mask w) < 2 ^ w :=
  Nat.and_lt_two_pow n (mask_lt_two_pow w)

/-- **Wrapping**: `n % 2 ^ bits`, computed as `n &&& mask bits` (`val_ofNatWrap`). -/
def ofNatWrap (n : Nat) : PackedNat bits := ⟨Nat.land n (mask bits), land_mask_lt n bits⟩

theorem lt_of_shiftRight_eq_zero {n : Nat} (h : Nat.shiftRight n bits = 0) : n < 2 ^ bits := by
  have : n / 2 ^ bits = 0 := by rw [← Nat.shiftRight_eq_div_pow]; exact h
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos bits)).1 this

/-- **Checked**: `some n` when `n < 2 ^ bits` (tested as `n >>> bits = 0`), else `none`. -/
def ofNat? (n : Nat) : Option (PackedNat bits) :=
  if h : Nat.shiftRight n bits = 0 then some ⟨n, lt_of_shiftRight_eq_zero h⟩ else none

/-- The same number as a `BitVec`. -/
def toBitVec (x : PackedNat bits) : BitVec bits := BitVec.ofNatLT x.val x.isLt

/-- The same number as a `PackedNat`. -/
def ofBitVec (b : BitVec bits) : PackedNat bits := ⟨b.toNat, b.isLt⟩

/-! ## Split and join -/

theorem shiftLeft_lt {lo hi b : Nat} (hb : b < 2 ^ hi) : Nat.shiftLeft b lo < 2 ^ (lo + hi) := by
  show b <<< lo < _
  rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ lo)]
  exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos lo)

theorem join_lt {lo hi a b : Nat} (ha : a < 2 ^ lo) (hb : b < 2 ^ hi) :
    Nat.lor a (Nat.shiftLeft b lo) < 2 ^ (lo + hi) :=
  Nat.or_lt_two_pow
    (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    (shiftLeft_lt hb)

/-- `a` in the low `lo` bits and `b` above it: the value `a.val + 2 ^ lo * b.val`
(`val_join`). -/
def join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) : PackedNat (lo + hi) :=
  ⟨Nat.lor a.val (Nat.shiftLeft b.val lo), join_lt a.isLt b.isLt⟩

/-- The low `lo` bits. -/
def low (lo hi : Nat) (x : PackedNat (lo + hi)) : PackedNat lo :=
  ⟨Nat.land x.val (mask lo), land_mask_lt _ lo⟩

theorem shiftRight_lt {lo hi v : Nat} (h : v < 2 ^ (lo + hi)) : Nat.shiftRight v lo < 2 ^ hi := by
  show v >>> lo < _
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos lo), ← Nat.pow_add,
    Nat.add_comm]
  exact h

/-- The bits above the low `lo`. -/
def high (lo hi : Nat) (x : PackedNat (lo + hi)) : PackedNat hi :=
  ⟨Nat.shiftRight x.val lo, shiftRight_lt x.isLt⟩

/-- The low `lo` bits and the `hi` bits above them; `join` is its inverse. -/
def split (lo hi : Nat) (x : PackedNat (lo + hi)) : PackedNat lo × PackedNat hi :=
  (low lo hi x, high lo hi x)

/-! ## Slices, bytes and lanes -/

/-- The `w` bits from bit `off` (zero above `bits`). -/
def getSlice (x : PackedNat bits) (off w : Nat) : PackedNat w :=
  ⟨slice x.val off w, land_mask_lt _ w⟩

theorem setSlice_lt {v off w y n : Nat} (hv : v < 2 ^ n) (h : off + w ≤ n) :
    setSlice v off w y < 2 ^ n :=
  Nat.xor_lt_two_pow hv
    (Nat.lt_of_lt_of_le (shiftLeft_lt (land_mask_lt _ w)) (Nat.pow_le_pow_right (by decide) h))

/-- `x` with the `w` bits from bit `off` replaced by the low `w` bits of `y`; the slice must
fit (`off + w ≤ bits`). -/
def setSlice' (x : PackedNat bits) (off w y : Nat) (h : off + w ≤ bits) : PackedNat bits :=
  ⟨setSlice x.val off w y, setSlice_lt x.isLt h⟩

/-- Byte `i` (`0` least significant; `0` at and above `bits / 8`). -/
def getByte (x : PackedNat bits) (i : Nat) : UInt8 := byte x.val i

theorem byte_fits {i : Nat} (h : i < bits / 8) : 8 * i + 8 ≤ bits := by omega

/-- `x` with byte `i` replaced by `b`. -/
def setByte (x : PackedNat bits) (i : Fin (bits / 8)) (b : UInt8) : PackedNat bits :=
  setSlice' x (8 * i.val) 8 b.toNat (byte_fits i.isLt)

/-- Lane `i` of width `w` (bits `[w * i, w * i + w)`). -/
def getLane (w : Nat) (x : PackedNat bits) (i : Nat) : PackedNat w := getSlice x (w * i) w

theorem lane_fits {w i : Nat} (h : i < bits / w) : w * i + w ≤ bits := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by subst e; simp at h
  have := (Nat.le_div_iff_mul_le hw).1 (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul, Nat.mul_comm] at this
  exact this

/-- `x` with lane `i` of width `w` replaced by the low `w` bits of `y`. -/
def setLane (w : Nat) (x : PackedNat bits) (i : Fin (bits / w)) (y : Nat) : PackedNat bits :=
  setSlice' x (w * i.val) w y (lane_fits i.isLt)

/-! ## Bitwise operations -/

/-- Bitwise and. -/
def and (x y : PackedNat bits) : PackedNat bits :=
  ⟨Nat.land x.val y.val, Nat.and_lt_two_pow _ y.isLt⟩
/-- Bitwise or. -/
def or (x y : PackedNat bits) : PackedNat bits :=
  ⟨Nat.lor x.val y.val, Nat.or_lt_two_pow x.isLt y.isLt⟩
/-- Bitwise exclusive or. -/
def xor (x y : PackedNat bits) : PackedNat bits :=
  ⟨Nat.xor x.val y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩
/-- Bitwise complement within `bits` bits: `2 ^ bits - 1 - val`. -/
def not (x : PackedNat bits) : PackedNat bits :=
  ⟨Nat.xor x.val (mask bits), Nat.xor_lt_two_pow x.isLt (mask_lt_two_pow bits)⟩

theorem shiftRight_lt_of_lt {v n : Nat} (h : v < 2 ^ bits) : Nat.shiftRight v n < 2 ^ bits := by
  show v >>> n < _
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

/-- Logical shift right by `n`. -/
def shiftRight (x : PackedNat bits) (n : Nat) : PackedNat bits :=
  ⟨Nat.shiftRight x.val n, shiftRight_lt_of_lt x.isLt⟩

/-- **Wrapping** shift left by `n`: the low `bits` bits of `val * 2 ^ n`. -/
def shiftLeft (x : PackedNat bits) (n : Nat) : PackedNat bits :=
  ⟨Nat.land (Nat.shiftLeft x.val n) (mask bits), land_mask_lt _ bits⟩

instance : AndOp (PackedNat bits) := ⟨and⟩
instance : OrOp (PackedNat bits) := ⟨or⟩
instance : XorOp (PackedNat bits) := ⟨xor⟩
instance : Complement (PackedNat bits) := ⟨not⟩
instance : HShiftRight (PackedNat bits) Nat (PackedNat bits) := ⟨shiftRight⟩
instance : HShiftLeft (PackedNat bits) Nat (PackedNat bits) := ⟨shiftLeft⟩

/-! ## Order -/

instance : LE (PackedNat bits) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (PackedNat bits) := ⟨fun x y => x.val < y.val⟩
instance (x y : PackedNat bits) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (x.val ≤ y.val))
instance (x y : PackedNat bits) : Decidable (x < y) := inferInstanceAs (Decidable (x.val < y.val))
instance : Ord (PackedNat bits) := ⟨fun x y => compare x.val y.val⟩

end PackedNat

end Silmaril
