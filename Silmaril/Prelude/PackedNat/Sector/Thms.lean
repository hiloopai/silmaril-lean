module

public import Silmaril.Prelude.PackedNat.Sector.Defs
public import Silmaril.Prelude.PackedNat.Thms
public import Silmaril.Prelude.Sector.ChunkPage.Thms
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

end Silmaril
