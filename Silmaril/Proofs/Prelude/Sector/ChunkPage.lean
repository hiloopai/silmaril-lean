module

public import Silmaril.Prelude.Sector.ChunkPage.Defs
public import Silmaril.Prelude.Sector.Chunk.Thms
public import Silmaril.Prelude.Sector.Storage.Thms
import Init.Omega

/-! Proofs for `Silmaril.Prelude.Sector.ChunkPage.Thms`. -/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Proofs.Prelude.Sector.ChunkPage

open Silmaril Silmaril.ChunkPage

theorem len (c : Blake3Chunk) : c.toListLE.length = 1024 := Blake3Page.length_toListLE c

theorem length_toListLE (p : ChunkPage) : p.toListLE.length = 4096 := by
  simp [toListLE, len]

theorem chunk_setChunk_self (p : ChunkPage) (q : Fin 4) (c : Blake3Chunk) :
    (p.setChunk q c).chunk q = c := by
  match q with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨_ + 3, _⟩ => rfl

theorem chunk_setChunk_of_ne (p : ChunkPage) {q q' : Fin 4} (h : q ≠ q') (c : Blake3Chunk) :
    (p.setChunk q c).chunk q' = p.chunk q' := by
  match q, q' with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl h
  | ⟨a + 3, _⟩, ⟨b + 3, _⟩ =>
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    exact absurd rfl h
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨_ + 3, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨_ + 3, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨_ + 3, _⟩ => rfl
  | ⟨_ + 3, _⟩, ⟨0, _⟩ | ⟨_ + 3, _⟩, ⟨1, _⟩ | ⟨_ + 3, _⟩, ⟨2, _⟩ => rfl

/-- Chunk `q` is the slice `[1024 q, 1024 q + 1024)` of the bytes. -/
theorem toListLE_chunk (p : ChunkPage) (q : Fin 4) :
    (p.chunk q).toListLE = (p.toListLE.drop (1024 * q.val)).take 1024 := by
  simp only [toListLE, List.append_assoc]
  match q with
  | ⟨0, _⟩ => exact (List.take_left' (len _)).symm
  | ⟨1, _⟩ =>
    rw [show 1024 * 1 = 1024 from rfl, List.drop_left' (len _), List.take_left' (len _)]; rfl
  | ⟨2, _⟩ =>
    rw [show 1024 * 2 = 1024 + 1024 from rfl, ← List.drop_drop, List.drop_left' (len _),
      List.drop_left' (len _), List.take_left' (len _)]; rfl
  | ⟨n + 3, h⟩ =>
    obtain rfl : n = 0 := by omega
    rw [show 1024 * (0 + 3) = 1024 + (1024 + 1024) from rfl, ← List.drop_drop, ← List.drop_drop,
      List.drop_left' (len _), List.drop_left' (len _), List.drop_left' (len _),
      List.take_of_length_le (by rw [len]; exact Nat.le_refl _)]; rfl

theorem getElem?_toListLE (p : ChunkPage) (i : Fin 4096) :
    p.toListLE[i.val]? = some (p.getByte i) := by
  have hq : chunkIndex i = ⟨i.val / 1024, by omega⟩ := rfl
  have key : p.toListLE[i.val]? = (p.chunk (chunkIndex i)).toListLE[i.val % 1024]? := by
    rw [toListLE_chunk, List.getElem?_take, List.getElem?_drop,
      ite_eq_left_iff.mpr (fun h => absurd (Nat.mod_lt _ (by decide)) h)]
    congr 1
    simp only [chunkIndex]
    omega
  rw [key, show i.val % 1024 = (chunkOffset i).val from rfl, Blake3Chunk.getElem?_toListLE]
  rfl

theorem getByte_setByte_self (p : ChunkPage) (i : Fin 4096) (b : UInt8) :
    (p.setByte i b).getByte i = b := by
  simp only [getByte, setByte, chunk_setChunk_self, Blake3Page.getByte_setByte_self]

theorem getByte_setByte_of_ne (p : ChunkPage) {i j : Fin 4096} (h : i ≠ j) (b : UInt8) :
    (p.setByte i b).getByte j = p.getByte j := by
  unfold getByte setByte
  by_cases hq : chunkIndex i = chunkIndex j
  · rw [← hq, chunk_setChunk_self, Blake3Page.getByte_setByte_of_ne]
    intro e
    apply h
    apply Fin.ext
    have e1 := congrArg Fin.val hq
    have e2 := congrArg Fin.val e
    simp only [chunkIndex, chunkOffset] at e1 e2
    omega
  · rw [chunk_setChunk_of_ne p hq]

theorem toListLE_ofListLE (bs : List UInt8) (h : bs.length = 4096) :
    (ofListLE bs).toListLE = bs := by
  simp only [ofListLE, toListLE]
  rw [Blake3Chunk.toListLE_ofListLE _ (by simp [h]), Blake3Chunk.toListLE_ofListLE _ (by simp [h]),
    Blake3Chunk.toListLE_ofListLE _ (by simp [h]), Blake3Chunk.toListLE_ofListLE _ (by simp [h])]
  rw [show bs.drop 2048 = (bs.drop 1024).drop 1024 by rw [List.drop_drop],
    show bs.drop 3072 = ((bs.drop 1024).drop 1024).drop 1024 by rw [List.drop_drop, List.drop_drop],
    List.append_assoc, List.append_assoc, List.take_append_drop, List.take_append_drop,
    List.take_append_drop]

theorem toListLE_zero : zero.toListLE = List.replicate 4096 0 := by
  simp only [zero, toListLE, Blake3Chunk.toListLE_zero, List.replicate_append_replicate]

theorem getByte_sector [LawfulStoragePage ChunkPage] (p : ChunkPage) (k : Fin 8) (r : Fin 512) :
    (p.sector k).getByte r = p.getByte ⟨512 * k.val + r.val, by omega⟩ := by
  rcases k with ⟨k, hk⟩
  have hk_cases :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [StoragePage.chunk, StoragePage.getByte, ChunkPage.sector, ChunkPage.chunk,
      Blake3Page.getByte_first] using
      (StoragePage.getByte_chunk (P := ChunkPage) p 0 ⟨r.val, by omega⟩)
  · simpa [StoragePage.chunk, StoragePage.getByte, ChunkPage.sector, ChunkPage.chunk,
      Blake3Page.getByte_second, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (StoragePage.getByte_chunk (P := ChunkPage) p 0 ⟨512 + r.val, by omega⟩)
  · simpa [StoragePage.chunk, StoragePage.getByte, ChunkPage.sector, ChunkPage.chunk,
      Blake3Page.getByte_first, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (StoragePage.getByte_chunk (P := ChunkPage) p 1 ⟨r.val, by omega⟩)
  · simpa [StoragePage.chunk, StoragePage.getByte, ChunkPage.sector, ChunkPage.chunk,
      Blake3Page.getByte_second, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (StoragePage.getByte_chunk (P := ChunkPage) p 1 ⟨512 + r.val, by omega⟩)
  · simpa [StoragePage.chunk, StoragePage.getByte, ChunkPage.sector, ChunkPage.chunk,
      Blake3Page.getByte_first, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (StoragePage.getByte_chunk (P := ChunkPage) p 2 ⟨r.val, by omega⟩)
  · simpa [StoragePage.chunk, StoragePage.getByte, ChunkPage.sector, ChunkPage.chunk,
      Blake3Page.getByte_second, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (StoragePage.getByte_chunk (P := ChunkPage) p 2 ⟨512 + r.val, by omega⟩)
  · simpa [StoragePage.chunk, StoragePage.getByte, ChunkPage.sector, ChunkPage.chunk,
      Blake3Page.getByte_first, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (StoragePage.getByte_chunk (P := ChunkPage) p (⟨3, by decide⟩ : Fin 4) ⟨r.val, by omega⟩)
  · simpa [StoragePage.chunk, StoragePage.getByte, ChunkPage.sector, ChunkPage.chunk,
      Blake3Page.getByte_second, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (StoragePage.getByte_chunk (P := ChunkPage) p (⟨3, by decide⟩ : Fin 4)
        ⟨512 + r.val, by omega⟩)

end Silmaril.Proofs.Prelude.Sector.ChunkPage
