module

public import Silmaril.Prelude.PackedNat.Defs
public import Silmaril.Prelude.Sector.ChunkPage.Defs

/-! # Sectors, BLAKE3 chunks and chunk pages as packed numbers

The split representations of `Silmaril.Prelude.Sector` and the single-number `PackedNat` share
the little-endian layout, so converting between them moves no byte:

| split representation | packed | `toPacked` |
|---|---|---|
| `Sector` (`val < 2 ^ 4096`) | `Packed4096` | the same `val` |
| `Blake3Chunk` (= `Blake3Page`, two sectors) | `Packed8192` | `join first second`, whose value is `Blake3Page.toNat` |

The chunk conversions are named `Blake3Page.toPacked` and `Blake3Page.ofPacked`, so that
`c.toPacked` works both for `c : Blake3Chunk` (an `abbrev`) and for the `Blake3Page` results of
`Blake3Page.setByte` and `Blake3Page.ofNatWrap`.
| `ChunkPage` (four chunks) | `Packed32768` | `join (join c0 c1) (join c2 c3)` |

`Packed8192.toSectors` / `ofSectors` give the same 1024-byte split without the page structure:
the low sector is `val &&& mask 4096`, and the high sector is `val >>> 4096`, with no mask
because the bound already applies.

`ofPacked` is the inverse in each case (`split`, `low`, `high`). Byte `i` and byte updates agree
(`getByte_toPacked`, `toPacked_setByte`), and chunk `q` of a page is lane `q` of width `8192`
of its packed value (`ChunkPage.chunk_toPacked`). Theorems are in
`Silmaril.Prelude.PackedNat.Sector.Thms`.

These are conversions, not a change of representation: `ChunkPage` keeps four 8192-bit numbers
so that extracting a chunk is a field projection, and `benchmarks/packed-nat` measures when the
single number or the split form is cheaper for the kernel.
-/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril

/-- The sector's number as a `Packed4096`. -/
def Sector.toPacked (s : Sector) : Packed4096 := ⟨s.val, s.isLt⟩

/-- The sector of a `Packed4096`. -/
def Sector.ofPacked (x : Packed4096) : Sector := ⟨x.val, x.isLt⟩

/-- The chunk's number `first.val + 2 ^ 4096 * second.val` (`Blake3Page.toNat`) as a
`Packed8192`. -/
def Blake3Page.toPacked (c : Blake3Page) : Packed8192 :=
  PackedNat.join c.first.toPacked c.second.toPacked

/-- The chunk of a `Packed8192`: the low and high 4096 bits as its two sectors. -/
def Blake3Page.ofPacked (x : Packed8192) : Blake3Page :=
  ⟨Sector.ofPacked (PackedNat.low 4096 4096 x), Sector.ofPacked (PackedNat.high 4096 4096 x)⟩

/-- Split a 1024-byte number into its two 512-byte sectors, low first. The low sector is
`val &&& mask 4096` and the high sector is `val >>> 4096`, a constant shift with no mask: the
bound `val < 2 ^ 8192` already keeps it below `2 ^ 4096`. -/
def Packed8192.toSectors (x : Packed8192) : Sector × Sector :=
  (Sector.ofPacked (PackedNat.low 4096 4096 x), Sector.ofPacked (PackedNat.high 4096 4096 x))

/-- Concatenate two sectors, `lo` in bytes `0 … 511`: `lo.val ||| hi.val <<< 4096`. -/
def Packed8192.ofSectors (lo hi : Sector) : Packed8192 := PackedNat.join lo.toPacked hi.toPacked

/-- The page's 4096 bytes as one `Packed32768`, chunk `q` in bits `[8192 q, 8192 q + 8192)`. -/
def ChunkPage.toPacked (p : ChunkPage) : Packed32768 :=
  PackedNat.join (PackedNat.join p.c0.toPacked p.c1.toPacked)
    (PackedNat.join p.c2.toPacked p.c3.toPacked)

/-- The page of a `Packed32768`: its four 8192-bit lanes as chunks. -/
def ChunkPage.ofPacked (x : Packed32768) : ChunkPage :=
  let l := PackedNat.low 16384 16384 x
  let h := PackedNat.high 16384 16384 x
  ⟨Blake3Page.ofPacked (PackedNat.low 8192 8192 l),
    Blake3Page.ofPacked (PackedNat.high 8192 8192 l),
    Blake3Page.ofPacked (PackedNat.low 8192 8192 h),
    Blake3Page.ofPacked (PackedNat.high 8192 8192 h)⟩

end Silmaril
