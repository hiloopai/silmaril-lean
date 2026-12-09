module

public import Silmaril.Prelude.PackedNat.Defs

/-! # The log-byte-size family `PackedLog h = PackedNat (8 * 2 ^ h)`

`PackedLog h` holds `2 ^ h` bytes: the width of a height-`h` binary tree of bytes such as
`Silmaril.Machine.Page.Page h`. The named heights reduce to the named widths by `rfl`:

| height | `PackedLog h` | bytes | `Machine.Page` alias |
|---:|---|---:|---|
| 4 | `Packed128` | 16 | |
| 5 | `Packed256` | 32 | |
| 6 | `Packed512` | 64 | |
| 7 | `Packed1024` | 128 | |
| 8 | `Packed2048` | 256 | |
| 9 | `Packed4096` | 512 | `Page512` |
| 10 | `Packed8192` | 1024 | `Page1K` |
| 11 | `Packed16384` | 2048 | `Page2K` |
| 12 | `Packed32768` | 4096 | `Page4K` |

`8 * 2 ^ (h + 1)` and `8 * 2 ^ h + 8 * 2 ^ h` are equal but not definitionally so for a variable
`h`. `PackedLog.join` and `PackedLog.split` therefore rebuild the structure around the generic
`join`/`low`/`high` value rather than casting it. The left (first) half is the low half: bytes
`0 … 2 ^ h - 1` (`PackedLog.getByte_join`).

At the named heights `join`, `low` and `high` agree with the named API in
`Silmaril.Prelude.PackedNat.Named`. For example, `PackedLog.join_eq_ofHalves_8192 :
join a b = Packed8192.ofHalves a b` and `low_eq_lowHalf_8192`. The family is a layer over the
named types: named code never needs it.

`PackedLog.uniform h b` is `2 ^ h` copies of the byte `b`, built by `h` joins. Laws are in
`Silmaril.Prelude.PackedNat.Log.Thms`.
-/

@[expose] public section

namespace Silmaril

/-- `2 ^ h` bytes as one packed number. -/
abbrev PackedLog (h : Nat) := PackedNat (8 * 2 ^ h)

namespace PackedLog

theorem width_succ (h : Nat) : 8 * 2 ^ (h + 1) = 8 * 2 ^ h + 8 * 2 ^ h := by
  rw [Nat.pow_succ]; omega

/-- `a` in bytes `0 … 2 ^ h - 1`, `b` in bytes `2 ^ h … 2 ^ (h + 1) - 1`. -/
def join {h : Nat} (a b : PackedLog h) : PackedLog (h + 1) :=
  ⟨(PackedNat.join a b).val, by rw [width_succ]; exact (PackedNat.join a b).isLt⟩

/-- The low half. -/
def low {h : Nat} (x : PackedLog (h + 1)) : PackedLog h :=
  PackedNat.low (8 * 2 ^ h) (8 * 2 ^ h) ⟨x.val, by rw [← width_succ]; exact x.isLt⟩

/-- The high half. -/
def high {h : Nat} (x : PackedLog (h + 1)) : PackedLog h :=
  PackedNat.high (8 * 2 ^ h) (8 * 2 ^ h) ⟨x.val, by rw [← width_succ]; exact x.isLt⟩

/-- The low and high halves; `join` is its inverse. -/
def split {h : Nat} (x : PackedLog (h + 1)) : PackedLog h × PackedLog h := (low x, high x)

/-- `2 ^ h` copies of the byte `b`. -/
def uniform : (h : Nat) → UInt8 → PackedLog h
  | 0, b => ⟨b.toNat, b.toNat_lt⟩
  | h + 1, b => join (uniform h b) (uniform h b)

end PackedLog

end Silmaril
