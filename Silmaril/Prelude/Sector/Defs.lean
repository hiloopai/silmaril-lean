module

public import Silmaril.Prelude.Bytes.Digits.Thms
public import Init.Data.Vector.Basic

/-! # Sectors: exactly 512 bytes as a bounded natural number

`Sector` is a 512-byte value stored as one natural number `val < 2 ^ 4096`. Byte `i` is the
base-256 digit `i` of `val`: the representation is **little-endian**, so byte `0` is the least
significant byte and the first byte of `toBytesLE`.

The digit functions are those of kernel bytes (`Silmaril.KBytes.unpack` and
`Silmaril.KBytes.leVal`), so a sector's bytes are the bytes of a 512-byte `KBytes` leaf.

## Constructors

| name | input | behaviour on an out-of-range value |
|---|---|---|
| `Sector.mk` / `ofNatLt` | `n` with a proof `n < 2 ^ 4096` | impossible (the proof is required) |
| `ofNat?` | any `n` | **checked**: `none` |
| `ofNatWrap` | any `n` | **wrapping**: `n % 2 ^ 4096` |
| `ofBytesLE`, `ofBytesBE` | `Vector UInt8 512` | total (every vector is in range) |
| `ofListLE?`, `ofListBE?` | `List UInt8` | **checked** on the length: `none` unless it is 512 |

## Byte views

`toBytesLE s` lists byte `0` first; `toBytesBE s` is its reverse (most significant byte first).
`getByte s i` is byte `i` of `toBytesLE s`; `setByte s i b` replaces it. All are total on the
fixed index type `Fin 512`.

## Order

`≤`, `<` and `compare` are those of `val`: the numeric order of the little-endian number, which is
the lexicographic order of `toBytesBE` (most significant byte first).

## Elaboration of `2 ^ 4096`

Lean's elaborator does not evaluate `2 ^ k` for `k` above `exponentiation.threshold` (256 by
default) and warns instead. These modules set it to `8192` so that `n < 2 ^ 4096` and
`decide` on concrete sectors elaborate; a client that states such facts needs the same option.
The kernel has no such threshold.

Laws are in `Silmaril.Prelude.Sector.Thms`, with longer proofs in
`Silmaril.Proofs.Prelude.Sector`.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril

/-- A sector: exactly 512 bytes, as the little-endian natural number `val < 2 ^ 4096`. -/
structure Sector where
  /-- The little-endian value of the 512 bytes. -/
  val : Nat
  /-- Every 512-byte value is below `2 ^ 4096 = 256 ^ 512`. -/
  isLt : val < 2 ^ 4096
  deriving DecidableEq

namespace Sector

/-- The number of bytes in a sector. -/
abbrev size : Nat := 512

/-- The number of bits in a sector, `8 * size`. -/
abbrev bits : Nat := 4096

/-- The exclusive bound on `val`: `2 ^ 4096`, also `256 ^ 512`. -/
abbrev bound : Nat := 2 ^ 4096

/-! ## Constructors -/

/-- The sector of a value known to be in range. -/
def ofNatLt (n : Nat) (h : n < 2 ^ 4096) : Sector := ⟨n, h⟩

/-- The all-zero sector. -/
def zero : Sector := ⟨0, Nat.two_pow_pos 4096⟩

instance : Inhabited Sector := ⟨zero⟩

/-- **Checked**: the sector of `n`, or `none` when `n ≥ 2 ^ 4096`. -/
def ofNat? (n : Nat) : Option Sector :=
  if h : n < 2 ^ 4096 then some ⟨n, h⟩ else none

/-- **Wrapping**: the sector of `n % 2 ^ 4096` (the low 512 bytes of `n`). -/
def ofNatWrap (n : Nat) : Sector := ⟨n % 2 ^ 4096, Nat.mod_lt _ (Nat.two_pow_pos 4096)⟩

/-! ## Bytes -/

/-- The 512 bytes, least significant first (byte `0` first). -/
def toListLE (s : Sector) : List UInt8 := KBytes.unpack 512 s.val

/-- The 512 bytes, most significant first (byte `511` first). -/
def toListBE (s : Sector) : List UInt8 := (toListLE s).reverse

/-- The 512 bytes, least significant first (byte `0` first). -/
def toBytesLE (s : Sector) : Vector UInt8 512 :=
  ⟨(toListLE s).toArray, by simp [toListLE, KBytes.length_unpack]⟩

/-- The 512 bytes, most significant first (byte `511` first): the reverse of `toBytesLE`
(`Sector.toBytesBE_eq_reverse`), built from the list so that the kernel reduces it by structural
recursion. -/
def toBytesBE (s : Sector) : Vector UInt8 512 :=
  ⟨(toListBE s).toArray, by simp [toListBE, toListLE, KBytes.length_unpack]⟩

/-- The sector whose little-endian bytes are `v` (`v[0]` least significant). Total: every
512-byte vector is a sector: its value is below `256 ^ 512`, so the wrap never changes it
(`Sector.ofBytesLE_val`). -/
def ofBytesLE (v : Vector UInt8 512) : Sector := ofNatWrap (KBytes.leVal v.toList)

/-- The sector whose big-endian bytes are `v` (`v[0]` most significant): `ofBytesLE v.reverse`
(`Sector.ofBytesBE_eq`), reversing the list rather than the array. -/
def ofBytesBE (v : Vector UInt8 512) : Sector := ofNatWrap (KBytes.leVal v.toList.reverse)

/-- **Checked** on the length: the sector with little-endian bytes `bs`, or `none` unless
`bs.length = 512`. -/
def ofListLE? (bs : List UInt8) : Option Sector :=
  if h : bs.length = 512 then some (ofBytesLE ⟨bs.toArray, by simpa using h⟩) else none

/-- **Checked** on the length: the sector with big-endian bytes `bs`, or `none` unless
`bs.length = 512`. -/
def ofListBE? (bs : List UInt8) : Option Sector := ofListLE? bs.reverse

/-- Byte `i` (byte `0` least significant): digit `i` of `val` in base 256. -/
def getByte (s : Sector) (i : Fin 512) : UInt8 := UInt8.ofNat (s.val / 256 ^ i.val)

/-- `s` with byte `i` replaced by `b`; every other byte is unchanged. It rebuilds `val` from the
bytes below `i`, the new byte and the bytes above `i`, without listing the bytes. The result is
always below `2 ^ 4096` (`Sector.setByte_val`), so the wrap never changes it. -/
def setByte (s : Sector) (i : Fin 512) (b : UInt8) : Sector :=
  ofNatWrap (s.val % 256 ^ i.val + 256 ^ i.val * (b.toNat + 256 * (s.val / 256 ^ (i.val + 1))))

/-! ## Order -/

instance : LE Sector := ⟨fun s t => s.val ≤ t.val⟩
instance : LT Sector := ⟨fun s t => s.val < t.val⟩
instance (s t : Sector) : Decidable (s ≤ t) := inferInstanceAs (Decidable (s.val ≤ t.val))
instance (s t : Sector) : Decidable (s < t) := inferInstanceAs (Decidable (s.val < t.val))
instance : Ord Sector := ⟨fun s t => compare s.val t.val⟩

end Sector

end Silmaril
