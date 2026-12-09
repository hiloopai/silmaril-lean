module

public import Silmaril.Prelude.Sector.Defs

/-! # BLAKE3 pages: 1024 bytes as two sectors

A BLAKE3 chunk holds 1024 input bytes. `Blake3Page` stores them as two `Sector`s in **stream
order**: `first` holds bytes `0 … 511`, `second` bytes `512 … 1023`.

## Agreement with a 1024-byte bounded number

The page's number `toNat p = first.val + 2 ^ 4096 * second.val` is below `2 ^ 8192`, and it is
the little-endian value of the 1024 bytes in stream order (`Blake3Page.toNat_eq_leVal`): byte
`i` of the page is base-256 digit `i` of `toNat` (`Blake3Page.getByte_toNat`). A 1024-byte chunk
stored as one bounded number `< 2 ^ 8192` with the same little-endian convention therefore
converts by `toNat` / `ofNatWrap` with no byte shuffling, and its numeric order is the page order.
This module does not define such a chunk type; it supplies the conversions an adapter needs.

## Order

`p < q` is `p.toNat < q.toNat`: lexicographic on `(second, first)`
(`Blake3Page.lt_iff_lex`), which is `memcmp` order on the big-endian bytes `toListBE`
(`Blake3Page.lt_iff_toListBE_lt`). It is a total order for sorting and deduplication; it is not
the order of pages in a BLAKE3 input (that is the chunk counter, outside this type).

This module defines no hashing; BLAKE3 compression and tree shapes are in `Silmaril.Crypto`.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril

/-- The 1024 input bytes of one BLAKE3 chunk, as two 512-byte sectors in stream order. -/
structure Blake3Page where
  /-- Bytes `0 … 511`. -/
  first : Sector
  /-- Bytes `512 … 1023`. -/
  second : Sector
  deriving DecidableEq

namespace Blake3Page

/-- The number of bytes in a page. -/
abbrev size : Nat := 1024

/-- The all-zero page. -/
def zero : Blake3Page := ⟨Sector.zero, Sector.zero⟩

instance : Inhabited Blake3Page := ⟨zero⟩

/-! ## Numbers -/

/-- The little-endian value of the 1024 bytes: `first.val + 2 ^ 4096 * second.val < 2 ^ 8192`. -/
def toNat (p : Blake3Page) : Nat := p.first.val + 2 ^ 4096 * p.second.val

/-- **Wrapping**: the page of `n % 2 ^ 8192` (the low 1024 bytes of `n`). -/
def ofNatWrap (n : Nat) : Blake3Page := ⟨Sector.ofNatWrap n, Sector.ofNatWrap (n / 2 ^ 4096)⟩

/-- **Checked**: the page of `n`, or `none` when `n ≥ 2 ^ 8192`. -/
def ofNat? (n : Nat) : Option Blake3Page :=
  if n < 2 ^ 8192 then some (ofNatWrap n) else none

/-! ## Bytes -/

/-- The 1024 bytes in stream order (the little-endian bytes of `toNat`). -/
def toListLE (p : Blake3Page) : List UInt8 := p.first.toListLE ++ p.second.toListLE

/-- The 1024 bytes, most significant (byte `1023`) first. -/
def toListBE (p : Blake3Page) : List UInt8 := p.second.toListBE ++ p.first.toListBE

/-- The 1024 bytes in stream order. -/
def toBytes (p : Blake3Page) : Vector UInt8 1024 :=
  ⟨(toListLE p).toArray, by simp [toListLE, Sector.toListLE, KBytes.length_unpack]⟩

/-- The page of 1024 bytes in stream order. Total: every 1024-byte vector is a page. -/
def ofBytes (v : Vector UInt8 1024) : Blake3Page := ofNatWrap (KBytes.leVal v.toList)

/-- **Checked** on the length: the page of `bs` in stream order, or `none` unless
`bs.length = 1024`. -/
def ofList? (bs : List UInt8) : Option Blake3Page :=
  if bs.length = 1024 then some (ofNatWrap (KBytes.leVal bs)) else none

/-- Byte `i` in stream order. -/
def getByte (p : Blake3Page) (i : Fin 1024) : UInt8 :=
  if h : i.val < 512 then p.first.getByte ⟨i.val, h⟩
  else p.second.getByte ⟨i.val - 512, by omega⟩

/-- `p` with byte `i` (stream order) replaced by `b`. Only the sector holding byte `i` changes. -/
def setByte (p : Blake3Page) (i : Fin 1024) (b : UInt8) : Blake3Page :=
  if h : i.val < 512 then { p with first := p.first.setByte ⟨i.val, h⟩ b }
  else { p with second := p.second.setByte ⟨i.val - 512, by omega⟩ b }

/-! ## Order -/

instance : LE Blake3Page := ⟨fun p q => p.toNat ≤ q.toNat⟩
instance : LT Blake3Page := ⟨fun p q => p.toNat < q.toNat⟩
instance (p q : Blake3Page) : Decidable (p ≤ q) :=
  inferInstanceAs (Decidable (p.toNat ≤ q.toNat))
instance (p q : Blake3Page) : Decidable (p < q) :=
  inferInstanceAs (Decidable (p.toNat < q.toNat))
instance : Ord Blake3Page := ⟨fun p q => compare p.toNat q.toNat⟩

end Blake3Page

end Silmaril
