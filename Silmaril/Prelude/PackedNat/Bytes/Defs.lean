module

public import Silmaril.Prelude.PackedNat.Defs
public import Silmaril.Prelude.Sector.Digits.Thms

/-! # Fixed-width bounded naturals as little-endian bytes

`toListLE x` is the `bits / 8` bytes of `x`, least significant first (`KBytes.unpack`). From
bytes:

| name | input | too long (`bits / 8 < length`) | shorter |
|---|---|---|---|
| `ofListLE?` | `List UInt8` | **checked**: `none` | zero-padded at the high end |
| `ofListLEWrap` | `List UInt8` | **wrapping**: the low `bits` bits | zero-padded at the high end |

So `ofListLE? bs = some x` makes `x.toListLE = bs ++ List.replicate (bits / 8 - bs.length) 0`
and `x.getByte i = bs[i]?.getD 0`. Truncation happens only in `ofListLEWrap`. For a width that
is not a multiple of 8, `toListLE` lists the whole bytes only. Laws are in
`Silmaril.Prelude.PackedNat.Bytes.Thms`.
-/

@[expose] public section

namespace Silmaril.PackedNat

variable {bits : Nat}

/-- The `bits / 8` little-endian bytes. -/
def toListLE (x : PackedNat bits) : List UInt8 := KBytes.unpack (bits / 8) x.val

theorem leVal_lt_of_length_le {bs : List UInt8} (h : bs.length ≤ bits / 8) :
    KBytes.leVal bs < 2 ^ bits :=
  Nat.lt_of_lt_of_le (Base256.leVal_lt bs) (by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega))

/-- **Checked**: the little-endian bytes `bs`, zero-padded at the high end, or `none` when there
are more than `bits / 8` of them. -/
def ofListLE? (bs : List UInt8) : Option (PackedNat bits) :=
  if h : bs.length ≤ bits / 8 then some ⟨KBytes.leVal bs, leVal_lt_of_length_le h⟩ else none

/-- **Wrapping**: the low `bits` bits of the little-endian bytes `bs`. -/
def ofListLEWrap (bs : List UInt8) : PackedNat bits := ofNatWrap (KBytes.leVal bs)

end Silmaril.PackedNat
