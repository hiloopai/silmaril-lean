module

public import Silmaril.Prelude.PackedNat.Defs

/-! # Named fixed-width numbers: halves and concatenation

The public fixed-width types are the nine named widths of `Silmaril.Prelude.PackedNat.Defs`:

| type | bits | bytes | halves | `lowHalf` | `highHalf` |
|---|---:|---:|---|---|---|
| `Packed128` | 128 | 16 | `PackedNat 64` | `x.val &&& mask 64` | `x.val >>> 64` |
| `Packed256` | 256 | 32 | `Packed128` | `x.val &&& mask 128` | `x.val >>> 128` |
| `Packed512` | 512 | 64 | `Packed256` | `x.val &&& mask 256` | `x.val >>> 256` |
| `Packed1024` | 1024 | 128 | `Packed512` | `x.val &&& mask 512` | `x.val >>> 512` |
| `Packed2048` | 2048 | 256 | `Packed1024` | `x.val &&& mask 1024` | `x.val >>> 1024` |
| `Packed4096` | 4096 | 512 | `Packed2048` | `x.val &&& mask 2048` | `x.val >>> 2048` |
| `Packed8192` | 8192 | 1024 | `Packed4096` | `x.val &&& mask 4096` | `x.val >>> 4096` |
| `Packed16384` | 16384 | 2048 | `Packed8192` | `x.val &&& mask 8192` | `x.val >>> 8192` |
| `Packed32768` | 32768 | 4096 | `Packed16384` | `x.val &&& mask 16384` | `x.val >>> 16384` |

Each `PackedW` splits into two `PackedW/2` and concatenates back, **little-endian**: the low half
holds bytes `0 … W/16 - 1` and the high half the bytes above. The operations are concrete shifts
and masks:
- `lowHalf x` is `x.val &&& mask (W/2)`;
- `highHalf x` is `x.val >>> (W/2)`, with no mask: the bound `x.val < 2 ^ W` already keeps the
  shifted value below `2 ^ (W/2)`;
- `ofHalves lo hi` is `lo.val ||| hi.val <<< (W/2)`.

The laws (`Silmaril.Prelude.PackedNat.Named.Thms`) are stated at the named types with numeral
widths and byte counts, so consumers never see `lo + hi`, `8 * 2 ^ h` or a generic index.
Each one is an instance of a generic `PackedNat` law; nothing is proved twice.

## Aliases, not nominal wrappers

`Packed8192` is an `abbrev` for `PackedNat 8192`, not a `structure` wrapping it as `UInt64`
wraps `BitVec 64`, for three reasons:
- **One representation.** Every bridge (`Sector`, `Blake3Page`, `ChunkPage`, `O256`,
  `Machine.Page`) and every instance (`DecidableEq`, `Ord`, `^^^`, `Zero`, …) applies unchanged.
  A wrapper would need a second copy of each, or coercions at every use: a shadow type.
- **No compiled-code reason.** `UInt64` is nominal because the compiler stores it unboxed. A
  multi-word `Nat` is boxed either way.
- **Types stay apart.** Different widths are already different types (`Packed4096` is not
  `Packed8192`), so the alias cannot mix sizes.

The alias has two costs:
- A generic `join` produces `PackedNat (4096 + 4096)`, which is only definitionally
  `Packed8192`. `ofHalves` and the named halves give the concrete type directly.
- The result of a generic operation (`setByte`, `^^^`, `ofNatWrap`, …) is displayed as
  `PackedNat 8192`, and dot notation on it finds only `PackedNat.*`. Call a named operation on it
  by its full name: `Packed8192.lowHalf (x.setByte i v)`.

## Edge cases

- **Alignment.** Every named width is a whole number of bytes, so no byte straddles the
  boundary between halves.
- **Reads.** `getByte i` takes a `Nat` and reads `0` at and above the byte count.
- **Writes.** `setByte` takes `Fin (W / 8)`.
- **Constructors.** `ofNat?` rejects `n ≥ 2 ^ W`, and `ofNatWrap` keeps the low `W` bits.
- **Byte lists.** `ofListLE?` rejects more than `W / 8` bytes and zero-pads fewer at the high
  end. Only `ofListLEWrap` truncates (`Silmaril.Prelude.PackedNat.Bytes`).

Below 128 bits the native words are canonical (`UInt64` … `UInt8`, `Bool`; see
`Silmaril.Prelude.PackedNat.Words`). The generic log-size family `PackedLog h` and
`Machine.Page` are a separate layer (`Silmaril.Prelude.PackedNat.Log`,
`Silmaril.Machine.Page.Packed`); the named API does not depend on them.
-/

@[expose] public section

namespace Silmaril

/-! ## `Packed128` (16 bytes) -/

/-- Bytes `0 … 7`: `x.val &&& mask 64`. -/
def Packed128.lowHalf (x : Packed128) : PackedNat 64 := PackedNat.low 64 64 x

/-- Bytes `8 … 15`: `x.val >>> 64`. -/
def Packed128.highHalf (x : Packed128) : PackedNat 64 := PackedNat.high 64 64 x

/-- `(lowHalf x, highHalf x)`. -/
def Packed128.halves (x : Packed128) : PackedNat 64 × PackedNat 64 := (x.lowHalf, x.highHalf)

/-- `lo` in bytes `0 … 7` and `hi` in bytes `8 … 15`:
`lo.val ||| hi.val <<< 64`. -/
def Packed128.ofHalves (lo hi : PackedNat 64) : Packed128 := PackedNat.join lo hi

/-! ## `Packed256` (32 bytes) -/

/-- Bytes `0 … 15`: `x.val &&& mask 128`. -/
def Packed256.lowHalf (x : Packed256) : Packed128 := PackedNat.low 128 128 x

/-- Bytes `16 … 31`: `x.val >>> 128`. -/
def Packed256.highHalf (x : Packed256) : Packed128 := PackedNat.high 128 128 x

/-- `(lowHalf x, highHalf x)`. -/
def Packed256.halves (x : Packed256) : Packed128 × Packed128 := (x.lowHalf, x.highHalf)

/-- `lo` in bytes `0 … 15` and `hi` in bytes `16 … 31`:
`lo.val ||| hi.val <<< 128`. -/
def Packed256.ofHalves (lo hi : Packed128) : Packed256 := PackedNat.join lo hi

/-! ## `Packed512` (64 bytes) -/

/-- Bytes `0 … 31`: `x.val &&& mask 256`. -/
def Packed512.lowHalf (x : Packed512) : Packed256 := PackedNat.low 256 256 x

/-- Bytes `32 … 63`: `x.val >>> 256`. -/
def Packed512.highHalf (x : Packed512) : Packed256 := PackedNat.high 256 256 x

/-- `(lowHalf x, highHalf x)`. -/
def Packed512.halves (x : Packed512) : Packed256 × Packed256 := (x.lowHalf, x.highHalf)

/-- `lo` in bytes `0 … 31` and `hi` in bytes `32 … 63`:
`lo.val ||| hi.val <<< 256`. -/
def Packed512.ofHalves (lo hi : Packed256) : Packed512 := PackedNat.join lo hi

/-! ## `Packed1024` (128 bytes) -/

/-- Bytes `0 … 63`: `x.val &&& mask 512`. -/
def Packed1024.lowHalf (x : Packed1024) : Packed512 := PackedNat.low 512 512 x

/-- Bytes `64 … 127`: `x.val >>> 512`. -/
def Packed1024.highHalf (x : Packed1024) : Packed512 := PackedNat.high 512 512 x

/-- `(lowHalf x, highHalf x)`. -/
def Packed1024.halves (x : Packed1024) : Packed512 × Packed512 := (x.lowHalf, x.highHalf)

/-- `lo` in bytes `0 … 63` and `hi` in bytes `64 … 127`:
`lo.val ||| hi.val <<< 512`. -/
def Packed1024.ofHalves (lo hi : Packed512) : Packed1024 := PackedNat.join lo hi

/-! ## `Packed2048` (256 bytes) -/

/-- Bytes `0 … 127`: `x.val &&& mask 1024`. -/
def Packed2048.lowHalf (x : Packed2048) : Packed1024 := PackedNat.low 1024 1024 x

/-- Bytes `128 … 255`: `x.val >>> 1024`. -/
def Packed2048.highHalf (x : Packed2048) : Packed1024 := PackedNat.high 1024 1024 x

/-- `(lowHalf x, highHalf x)`. -/
def Packed2048.halves (x : Packed2048) : Packed1024 × Packed1024 := (x.lowHalf, x.highHalf)

/-- `lo` in bytes `0 … 127` and `hi` in bytes `128 … 255`:
`lo.val ||| hi.val <<< 1024`. -/
def Packed2048.ofHalves (lo hi : Packed1024) : Packed2048 := PackedNat.join lo hi

/-! ## `Packed4096` (512 bytes) -/

/-- Bytes `0 … 255`: `x.val &&& mask 2048`. -/
def Packed4096.lowHalf (x : Packed4096) : Packed2048 := PackedNat.low 2048 2048 x

/-- Bytes `256 … 511`: `x.val >>> 2048`. -/
def Packed4096.highHalf (x : Packed4096) : Packed2048 := PackedNat.high 2048 2048 x

/-- `(lowHalf x, highHalf x)`. -/
def Packed4096.halves (x : Packed4096) : Packed2048 × Packed2048 := (x.lowHalf, x.highHalf)

/-- `lo` in bytes `0 … 255` and `hi` in bytes `256 … 511`:
`lo.val ||| hi.val <<< 2048`. -/
def Packed4096.ofHalves (lo hi : Packed2048) : Packed4096 := PackedNat.join lo hi

/-! ## `Packed8192` (1024 bytes) -/

/-- Bytes `0 … 511`: `x.val &&& mask 4096`. -/
def Packed8192.lowHalf (x : Packed8192) : Packed4096 := PackedNat.low 4096 4096 x

/-- Bytes `512 … 1023`: `x.val >>> 4096`. -/
def Packed8192.highHalf (x : Packed8192) : Packed4096 := PackedNat.high 4096 4096 x

/-- `(lowHalf x, highHalf x)`. -/
def Packed8192.halves (x : Packed8192) : Packed4096 × Packed4096 := (x.lowHalf, x.highHalf)

/-- `lo` in bytes `0 … 511` and `hi` in bytes `512 … 1023`:
`lo.val ||| hi.val <<< 4096`. -/
def Packed8192.ofHalves (lo hi : Packed4096) : Packed8192 := PackedNat.join lo hi

/-! ## `Packed16384` (2048 bytes) -/

/-- Bytes `0 … 1023`: `x.val &&& mask 8192`. -/
def Packed16384.lowHalf (x : Packed16384) : Packed8192 := PackedNat.low 8192 8192 x

/-- Bytes `1024 … 2047`: `x.val >>> 8192`. -/
def Packed16384.highHalf (x : Packed16384) : Packed8192 := PackedNat.high 8192 8192 x

/-- `(lowHalf x, highHalf x)`. -/
def Packed16384.halves (x : Packed16384) : Packed8192 × Packed8192 := (x.lowHalf, x.highHalf)

/-- `lo` in bytes `0 … 1023` and `hi` in bytes `1024 … 2047`:
`lo.val ||| hi.val <<< 8192`. -/
def Packed16384.ofHalves (lo hi : Packed8192) : Packed16384 := PackedNat.join lo hi

/-! ## `Packed32768` (4096 bytes) -/

/-- Bytes `0 … 2047`: `x.val &&& mask 16384`. -/
def Packed32768.lowHalf (x : Packed32768) : Packed16384 := PackedNat.low 16384 16384 x

/-- Bytes `2048 … 4095`: `x.val >>> 16384`. -/
def Packed32768.highHalf (x : Packed32768) : Packed16384 := PackedNat.high 16384 16384 x

/-- `(lowHalf x, highHalf x)`. -/
def Packed32768.halves (x : Packed32768) : Packed16384 × Packed16384 := (x.lowHalf, x.highHalf)

/-- `lo` in bytes `0 … 2047` and `hi` in bytes `2048 … 4095`:
`lo.val ||| hi.val <<< 16384`. -/
def Packed32768.ofHalves (lo hi : Packed16384) : Packed32768 := PackedNat.join lo hi

end Silmaril
