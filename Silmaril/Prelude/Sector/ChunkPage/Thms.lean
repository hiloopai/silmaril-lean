module

public import Silmaril.Prelude.Sector.ChunkPage.Defs
public import Silmaril.Prelude.Sector.Storage.Thms
import Silmaril.Proofs.Prelude.Sector.ChunkPage

/-! # Storage pages as four BLAKE3 chunks: theorems

`ChunkPage` is a lawful storage page (`instLawfulStoragePage`), so every theorem of
`Silmaril.Prelude.Sector.Storage.Thms` applies. It is also extensional: unlike
`Machine.Page.Page`, a byte string has exactly one `ChunkPage` (`toListLE_injective`).
Proofs are in `Silmaril.Proofs.Prelude.Sector.ChunkPage`.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.ChunkPage

theorem length_toListLE (p : ChunkPage) : p.toListLE.length = 4096 :=
  Proofs.Prelude.Sector.ChunkPage.length_toListLE p

theorem getElem?_toListLE (p : ChunkPage) (i : Fin 4096) :
    p.toListLE[i.val]? = some (p.getByte i) :=
  Proofs.Prelude.Sector.ChunkPage.getElem?_toListLE p i

/-- Chunk `q` is bytes `[1024 q, 1024 q + 1024)`. -/
theorem toListLE_chunk (p : ChunkPage) (q : Fin 4) :
    (p.chunk q).toListLE = (p.toListLE.drop (1024 * q.val)).take 1024 :=
  Proofs.Prelude.Sector.ChunkPage.toListLE_chunk p q

@[simp] theorem chunk_setChunk_self (p : ChunkPage) (q : Fin 4) (c : Blake3Chunk) :
    (p.setChunk q c).chunk q = c :=
  Proofs.Prelude.Sector.ChunkPage.chunk_setChunk_self p q c

theorem chunk_setChunk_of_ne (p : ChunkPage) {q q' : Fin 4} (h : q ≠ q') (c : Blake3Chunk) :
    (p.setChunk q c).chunk q' = p.chunk q' :=
  Proofs.Prelude.Sector.ChunkPage.chunk_setChunk_of_ne p h c

@[simp] theorem getByte_setByte_self (p : ChunkPage) (i : Fin 4096) (b : UInt8) :
    (p.setByte i b).getByte i = b :=
  Proofs.Prelude.Sector.ChunkPage.getByte_setByte_self p i b

theorem getByte_setByte_of_ne (p : ChunkPage) {i j : Fin 4096} (h : i ≠ j) (b : UInt8) :
    (p.setByte i b).getByte j = p.getByte j :=
  Proofs.Prelude.Sector.ChunkPage.getByte_setByte_of_ne p h b

theorem toListLE_ofListLE (bs : List UInt8) (h : bs.length = 4096) : (ofListLE bs).toListLE = bs :=
  Proofs.Prelude.Sector.ChunkPage.toListLE_ofListLE bs h

theorem toListLE_zero : zero.toListLE = List.replicate 4096 0 :=
  Proofs.Prelude.Sector.ChunkPage.toListLE_zero

instance instLawfulStoragePage : LawfulStoragePage ChunkPage where
  length_toListLE := length_toListLE
  getElem?_toListLE := getElem?_toListLE
  getByte_setByte_self := getByte_setByte_self
  getByte_setByte_of_ne := getByte_setByte_of_ne
  toListLE_ofListLE := toListLE_ofListLE
  toListLE_zero := toListLE_zero
  toListLE_chunk := toListLE_chunk

/-- Byte `r` of sector `k` is byte `512 k + r` of the 4096-byte page. -/
theorem getByte_sector (p : ChunkPage) (k : Fin 8) (r : Fin 512) :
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

/-- A `ChunkPage` is determined by its bytes. -/
theorem toListLE_injective {p p' : ChunkPage} (h : p.toListLE = p'.toListLE) : p = p' := by
  have e := fun q => StoragePage.chunk_eq_of_equiv (P := ChunkPage) h q
  cases p; cases p'
  exact ChunkPage.mk.injEq _ _ _ _ _ _ _ _ ▸ ⟨e 0, e 1, e 2, e 3⟩

/-- `ofListLE` and `toListLE` are inverse. -/
@[simp] theorem ofListLE_toListLE (p : ChunkPage) : ofListLE p.toListLE = p :=
  toListLE_injective (toListLE_ofListLE _ (length_toListLE p))

end Silmaril.ChunkPage
