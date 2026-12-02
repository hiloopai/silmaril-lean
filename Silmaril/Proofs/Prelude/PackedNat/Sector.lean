module

public import Silmaril.Prelude.PackedNat.Sector.Defs
public import Silmaril.Prelude.PackedNat.Thms
public import Silmaril.Prelude.Sector.Thms
public import Silmaril.Prelude.Sector.Page.Thms
public import Silmaril.Prelude.Sector.ChunkPage.Thms
public import Silmaril.Prelude.Sector.Digits.Thms
import Init.Omega

/-! Proofs for `Silmaril.Prelude.PackedNat.Sector.Thms`. -/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril.Proofs.Prelude.PackedNat.Sector

open Silmaril Silmaril.PackedNat

/-! ## Sectors -/

theorem sector_getByte_toPacked (s : Sector) (i : Fin 512) : s.toPacked.getByte i = s.getByte i := by
  rw [PackedNat.getByte_eq]; rfl

theorem sector_toPacked_setByte (s : Sector) (i : Fin 512) (b : UInt8) :
    (s.setByte i b).toPacked = s.toPacked.setByte i b := by
  apply PackedNat.ext
  show (s.val % 256 ^ i.val + 256 ^ i.val * (b.toNat + 256 * (s.val / 256 ^ (i.val + 1))))
      % 2 ^ 4096 = (s.toPacked.setByte i b).val
  rw [PackedNat.val_setByte, ← Base256.setDigit, Nat.mod_eq_of_lt]
  · rfl
  · rw [Sector.two_pow_4096]; exact Base256.setDigit_lt (Sector.val_lt s) i.isLt b

/-! ## Chunks -/

theorem chunk_val_toPacked (c : Blake3Chunk) : c.toPacked.val = c.toNat :=
  PackedNat.val_join _ _

theorem chunk_ofPacked_toPacked (c : Blake3Chunk) : Blake3Page.ofPacked c.toPacked = c := by
  show (⟨Sector.ofPacked (low 4096 4096 (join _ _)), Sector.ofPacked (high 4096 4096 (join _ _))⟩
    : Blake3Page) = c
  rw [low_join, high_join]; rfl

theorem chunk_toPacked_ofPacked (x : Packed8192) : (Blake3Page.ofPacked x).toPacked = x :=
  join_low_high 4096 4096 x

theorem chunk_ofPacked_eq (x : Packed8192) : Blake3Page.ofPacked x = Blake3Page.ofNatWrap x.val := by
  apply Blake3Page.toNat_injective
  rw [Blake3Page.toNat_ofNatWrap, Nat.mod_eq_of_lt x.isLt, ← chunk_val_toPacked,
    chunk_toPacked_ofPacked]

theorem chunk_getByte_toPacked (c : Blake3Chunk) (i : Fin 1024) :
    c.toPacked.getByte i = c.getByte i := by
  rw [PackedNat.getByte_eq, chunk_val_toPacked, Blake3Page.getByte_eq]; rfl

theorem chunk_getByte_toPacked_of_le (c : Blake3Chunk) {i : Nat} (h : 1024 ≤ i) :
    c.toPacked.getByte i = 0 :=
  PackedNat.getByte_eq_zero _ (by omega)

theorem chunk_toPacked_setByte (c : Blake3Chunk) (i : Fin 1024) (b : UInt8) :
    (c.setByte i b).toPacked = c.toPacked.setByte i b := by
  apply PackedNat.ext_getByte
  intro j
  by_cases hj : j < 1024
  · have e := chunk_getByte_toPacked (c.setByte i b) ⟨j, hj⟩
    simp only at e
    rw [e]
    by_cases hij : i.val = j
    · have : i = ⟨j, hj⟩ := Fin.ext hij
      subst this
      rw [Blake3Page.getByte_setByte_self]
      exact (PackedNat.getByte_setByte_self c.toPacked (bits := 8192) ⟨j, hj⟩ b).symm
    · rw [Blake3Page.getByte_setByte_of_ne c (fun e => hij (congrArg Fin.val e)),
        PackedNat.getByte_setByte_of_ne c.toPacked (bits := 8192) (i := ⟨i.val, i.isLt⟩) hij]
      exact (chunk_getByte_toPacked c ⟨j, hj⟩).symm
  · rw [chunk_getByte_toPacked_of_le _ (i := j) (by omega), PackedNat.getByte_eq_zero _ (i := j) (by omega)]

/-! ## Chunk pages -/

theorem page_ofPacked_toPacked (p : ChunkPage) : ChunkPage.ofPacked p.toPacked = p := by
  show ChunkPage.mk _ _ _ _ = p
  simp only [ChunkPage.toPacked, low_join, high_join, chunk_ofPacked_toPacked]

theorem page_toPacked_ofPacked (x : Packed32768) : (ChunkPage.ofPacked x).toPacked = x := by
  simp only [ChunkPage.ofPacked, ChunkPage.toPacked, chunk_toPacked_ofPacked]
  rw [join_low_high 8192 8192, join_low_high 8192 8192]
  exact join_low_high 16384 16384 x

/-- Byte `1024 q + j` of a page is byte `j` of chunk `q`. -/
theorem page_getByte_of (p : ChunkPage) (q : Fin 4) (j : Fin 1024) (i : Fin 4096)
    (h : i.val = 1024 * q.val + j.val) : p.getByte i = (p.chunk q).getByte j := by
  have hq : ChunkPage.chunkIndex i = q := Fin.ext (by simp only [ChunkPage.chunkIndex]; omega)
  have hj : ChunkPage.chunkOffset i = j := Fin.ext (by simp only [ChunkPage.chunkOffset]; omega)
  rw [ChunkPage.getByte, hq, hj]

theorem page_getByte_toPacked (p : ChunkPage) (i : Fin 4096) : p.toPacked.getByte i = p.getByte i := by
  rcases i with ⟨i, hi⟩
  show getByte p.toPacked i = p.getByte ⟨i, hi⟩
  rw [ChunkPage.toPacked, getByte_join _ _ (by decide)]
  split
  · rw [getByte_join _ _ (by decide)]
    split
    · rewrite [page_getByte_of p 0 ⟨i, by omega⟩ ⟨i, hi⟩ (by simp only; omega)]
      exact chunk_getByte_toPacked p.c0 ⟨i, by omega⟩
    · rewrite [page_getByte_of p 1 ⟨i - 8192 / 8, by omega⟩ ⟨i, hi⟩ (by simp only; omega)]
      exact chunk_getByte_toPacked p.c1 ⟨i - 8192 / 8, by omega⟩
  · rw [getByte_join _ _ (by decide)]
    split
    · rewrite [page_getByte_of p 2 ⟨i - (8192 + 8192) / 8, by omega⟩ ⟨i, hi⟩ (by simp only; omega)]
      exact chunk_getByte_toPacked p.c2 ⟨i - (8192 + 8192) / 8, by omega⟩
    · rewrite [page_getByte_of p 3 ⟨i - (8192 + 8192) / 8 - 8192 / 8, by omega⟩ ⟨i, hi⟩ (by simp only; omega)]
      exact chunk_getByte_toPacked p.c3 ⟨i - (8192 + 8192) / 8 - 8192 / 8, by omega⟩

theorem page_getByte_toPacked_of_le (p : ChunkPage) {i : Nat} (h : 4096 ≤ i) :
    p.toPacked.getByte i = 0 :=
  PackedNat.getByte_eq_zero _ (by omega)

theorem page_chunk_toPacked (p : ChunkPage) (q : Fin 4) :
    (p.chunk q).toPacked = p.toPacked.getLane 8192 q := by
  apply PackedNat.ext_getByte
  intro j
  by_cases hj : j < 1024
  · refine Eq.trans ?_ (getByte_getLane 1024 p.toPacked q.val hj).symm
    rw [page_getByte_toPacked p ⟨1024 * q.val + j, by omega⟩, page_getByte_of p q ⟨j, hj⟩ _ rfl]
    exact chunk_getByte_toPacked _ ⟨j, hj⟩
  · rw [chunk_getByte_toPacked_of_le _ (i := j) (by omega), PackedNat.getByte_eq_zero _ (by omega)]

theorem page_toPacked_setByte (p : ChunkPage) (i : Fin 4096) (b : UInt8) :
    (p.setByte i b).toPacked = p.toPacked.setByte i b := by
  apply PackedNat.ext_getByte
  intro j
  by_cases hj : j < 4096
  · rw [show j = (⟨j, hj⟩ : Fin 4096).val from rfl, page_getByte_toPacked]
    by_cases hij : i.val = j
    · have : i = ⟨j, hj⟩ := Fin.ext hij
      subst this
      rw [ChunkPage.getByte_setByte_self]
      exact (PackedNat.getByte_setByte_self p.toPacked (bits := 32768) ⟨j, hj⟩ b).symm
    · rw [ChunkPage.getByte_setByte_of_ne p (fun e => hij (congrArg Fin.val e)),
        PackedNat.getByte_setByte_of_ne p.toPacked (bits := 32768) (i := ⟨i.val, i.isLt⟩) hij]
      exact (page_getByte_toPacked p ⟨j, hj⟩).symm
  · rw [page_getByte_toPacked_of_le _ (i := j) (by omega), PackedNat.getByte_eq_zero _ (i := j) (by omega)]

end Silmaril.Proofs.Prelude.PackedNat.Sector
