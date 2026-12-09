module

public import Silmaril.Prelude.PackedNat.Sector.Defs
public import Silmaril.Prelude.PackedNat.Thms
public import Silmaril.Prelude.Sector.ChunkPage.Thms
public import Silmaril.Prelude.PackedNat.Named.Defs
import Silmaril.Proofs.Prelude.PackedNat.Sector

/-! # Sectors, BLAKE3 chunks and chunk pages as packed numbers: theorems

Round trips in both directions, the numeric value of each conversion, and agreement of byte
reads, byte updates and chunk extraction. Proofs are in
`Silmaril.Proofs.Prelude.PackedNat.Sector`.
-/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril

/-! ## Sectors (`Packed4096`) -/

@[simp] theorem Sector.val_toPacked (s : Sector) : s.toPacked.val = s.val := rfl

@[simp] theorem Sector.val_ofPacked (x : Packed4096) : (Sector.ofPacked x).val = x.val := rfl

@[simp] theorem Sector.ofPacked_toPacked (s : Sector) : Sector.ofPacked s.toPacked = s := rfl

@[simp] theorem Sector.toPacked_ofPacked (x : Packed4096) : (Sector.ofPacked x).toPacked = x := rfl

theorem Sector.toPacked_ofNatWrap (n : Nat) :
    (Sector.ofNatWrap n).toPacked = PackedNat.ofNatWrap n :=
  PackedNat.ext (PackedNat.val_ofNatWrap n).symm

theorem Sector.getByte_toPacked (s : Sector) (i : Fin 512) : s.toPacked.getByte i = s.getByte i :=
  Proofs.Prelude.PackedNat.Sector.sector_getByte_toPacked s i

theorem Sector.toPacked_setByte (s : Sector) (i : Fin 512) (b : UInt8) :
    (s.setByte i b).toPacked = s.toPacked.setByte i b :=
  Proofs.Prelude.PackedNat.Sector.sector_toPacked_setByte s i b

/-! ## BLAKE3 chunks (`Packed8192`) -/

/-- The packed value of a chunk is its number `Blake3Page.toNat`. -/
@[simp] theorem Blake3Page.val_toPacked (c : Blake3Chunk) : c.toPacked.val = c.toNat :=
  Proofs.Prelude.PackedNat.Sector.chunk_val_toPacked c

@[simp] theorem Blake3Page.ofPacked_toPacked (c : Blake3Chunk) :
    Blake3Page.ofPacked c.toPacked = c :=
  Proofs.Prelude.PackedNat.Sector.chunk_ofPacked_toPacked c

@[simp] theorem Blake3Page.toPacked_ofPacked (x : Packed8192) :
    (Blake3Page.ofPacked x).toPacked = x :=
  Proofs.Prelude.PackedNat.Sector.chunk_toPacked_ofPacked x

/-- `ofPacked` is the wrapping constructor on the packed value. -/
theorem Blake3Page.ofPacked_eq (x : Packed8192) :
    Blake3Page.ofPacked x = Blake3Page.ofNatWrap x.val :=
  Proofs.Prelude.PackedNat.Sector.chunk_ofPacked_eq x

theorem Blake3Page.getByte_toPacked (c : Blake3Chunk) (i : Fin 1024) :
    c.toPacked.getByte i = c.getByte i :=
  Proofs.Prelude.PackedNat.Sector.chunk_getByte_toPacked c i

theorem Blake3Page.toPacked_setByte (c : Blake3Chunk) (i : Fin 1024) (b : UInt8) :
    (c.setByte i b).toPacked = c.toPacked.setByte i b :=
  Proofs.Prelude.PackedNat.Sector.chunk_toPacked_setByte c i b

/-! ## Chunk pages (`Packed32768`) -/

@[simp] theorem ChunkPage.ofPacked_toPacked (p : ChunkPage) : ChunkPage.ofPacked p.toPacked = p :=
  Proofs.Prelude.PackedNat.Sector.page_ofPacked_toPacked p

@[simp] theorem ChunkPage.toPacked_ofPacked (x : Packed32768) :
    (ChunkPage.ofPacked x).toPacked = x :=
  Proofs.Prelude.PackedNat.Sector.page_toPacked_ofPacked x

theorem ChunkPage.getByte_toPacked (p : ChunkPage) (i : Fin 4096) :
    p.toPacked.getByte i = p.getByte i :=
  Proofs.Prelude.PackedNat.Sector.page_getByte_toPacked p i

/-- Chunk `q` of a page is lane `q` (of width 8192) of its packed value. -/
theorem ChunkPage.chunk_toPacked (p : ChunkPage) (q : Fin 4) :
    (p.chunk q).toPacked = p.toPacked.getLane 8192 q :=
  Proofs.Prelude.PackedNat.Sector.page_chunk_toPacked p q

theorem ChunkPage.toPacked_setByte (p : ChunkPage) (i : Fin 4096) (b : UInt8) :
    (p.setByte i b).toPacked = p.toPacked.setByte i b :=
  Proofs.Prelude.PackedNat.Sector.page_toPacked_setByte p i b

/-- The packed page's bytes are the page's bytes in stream order. -/
theorem ChunkPage.toListLE_eq_getByte_toPacked (p : ChunkPage) (i : Fin 4096) :
    p.toListLE[i.val]? = some (p.toPacked.getByte i) := by
  rw [ChunkPage.getByte_toPacked]; exact ChunkPage.getElem?_toListLE p i

/-! ## One 1024-byte number as two sectors -/

/-- The low sector is the masked value. -/
theorem Packed8192.val_toSectors_fst (x : Packed8192) :
    (x.toSectors.1).val = Nat.land x.val (PackedNat.mask 4096) := by
  show (PackedNat.low 4096 4096 x).val = _; rfl

/-- The high sector is the value shifted right by 4096 bits, with no mask. -/
theorem Packed8192.val_toSectors_snd (x : Packed8192) :
    (x.toSectors.2).val = Nat.shiftRight x.val 4096 := by
  show (PackedNat.high 4096 4096 x).val = _; rfl

/-- The same halves as remainder and quotient by `2 ^ 4096`. -/
theorem Packed8192.toSectors_val (x : Packed8192) :
    (x.toSectors.1).val = x.val % 2 ^ 4096 ∧ (x.toSectors.2).val = x.val / 2 ^ 4096 :=
  ⟨PackedNat.val_low 4096 4096 x, PackedNat.val_high 4096 4096 x⟩

theorem Packed8192.val_ofSectors (lo hi : Sector) :
    (Packed8192.ofSectors lo hi).val = lo.val + 2 ^ 4096 * hi.val :=
  PackedNat.val_join _ _

@[simp] theorem Packed8192.toSectors_ofSectors (lo hi : Sector) :
    (Packed8192.ofSectors lo hi).toSectors = (lo, hi) := by
  rw [Packed8192.toSectors, Packed8192.ofSectors, PackedNat.low_join, PackedNat.high_join]; rfl

@[simp] theorem Packed8192.ofSectors_toSectors (x : Packed8192) :
    Packed8192.ofSectors x.toSectors.1 x.toSectors.2 = x :=
  PackedNat.join_low_high 4096 4096 x

/-- Two 1024-byte numbers with the same sectors are equal. -/
theorem Packed8192.toSectors_injective {x y : Packed8192} (h : x.toSectors = y.toSectors) :
    x = y := by
  rw [← Packed8192.ofSectors_toSectors x, ← Packed8192.ofSectors_toSectors y, h]

@[simp] theorem Packed8192.ofSectors_zero : Packed8192.ofSectors Sector.zero Sector.zero = 0 :=
  PackedNat.join_zero_zero

@[simp] theorem Packed8192.toSectors_zero :
    (0 : Packed8192).toSectors = (Sector.zero, Sector.zero) := by
  rw [← Packed8192.ofSectors_zero, Packed8192.toSectors_ofSectors]

/-- Little-endian order: bytes `0 … 511` are the low sector, bytes `512 … 1023` the high one. -/
theorem Packed8192.getByte_eq_toSectors (x : Packed8192) (i : Fin 1024) :
    x.getByte i = if h : i.val < 512 then x.toSectors.1.getByte ⟨i.val, h⟩
      else x.toSectors.2.getByte ⟨i.val - 512, by omega⟩ := by
  have e := Blake3Page.getByte_toPacked (Blake3Page.ofPacked x) i
  rw [Blake3Page.toPacked_ofPacked] at e
  rw [e, Blake3Page.getByte]; rfl

/-- The sectors of a chunk are its `toSectors`. -/
theorem Blake3Page.toSectors_toPacked (c : Blake3Chunk) :
    c.toPacked.toSectors = (c.first, c.second) := by
  rw [Blake3Page.toPacked, ← Packed8192.ofSectors, Packed8192.toSectors_ofSectors]

/-- The sector split is the named halves, viewed as sectors. -/
theorem Packed8192.toSectors_eq_halves (x : Packed8192) :
    x.toSectors = (Sector.ofPacked x.lowHalf, Sector.ofPacked x.highHalf) := rfl

theorem Packed8192.ofSectors_eq_ofHalves (lo hi : Sector) :
    Packed8192.ofSectors lo hi = Packed8192.ofHalves lo.toPacked hi.toPacked := rfl

/-- A chunk page is its 4096-byte number, as halves of 2048 bytes. -/
theorem ChunkPage.toPacked_eq_ofHalves (p : ChunkPage) :
    p.toPacked = Packed32768.ofHalves (Packed16384.ofHalves p.c0.toPacked p.c1.toPacked)
      (Packed16384.ofHalves p.c2.toPacked p.c3.toPacked) := rfl

end Silmaril
