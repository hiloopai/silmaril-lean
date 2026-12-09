module

public import Silmaril.Prelude.Sector.Storage.Defs
public import Silmaril.Prelude.Sector.Chunk.Thms
import Silmaril.Proofs.Prelude.Sector.Storage

/-! # 4096-byte storage pages: generic theorems

Consequences of `LawfulStoragePage`, for every representation: byte access agrees with the byte
view, `setByte` is `List.set`, `Equiv` is pointwise byte equality, `convert` preserves bytes, and
chunks are byte ranges. Proofs are in `Silmaril.Proofs.Prelude.Sector.Storage`.
-/

@[expose] public section

namespace Silmaril.StoragePage

open LawfulStoragePage

variable {P : Type} [StoragePage P] [LawfulStoragePage P]

theorem getElem_toListLE (p : P) (i : Nat) (h : i < (toListLE p).length) :
    (toListLE p)[i] = getByte p ⟨i, by rwa [length_toListLE] at h⟩ :=
  Proofs.Prelude.Sector.Storage.getElem_toListLE p i h

/-- Two pages have the same bytes iff they agree at every byte. -/
theorem equiv_iff_getByte (p q : P) : Equiv p q ↔ ∀ i, getByte p i = getByte q i :=
  Proofs.Prelude.Sector.Storage.equiv_iff_getByte p q

/-- `setByte` is `List.set` on the byte view. -/
theorem toListLE_setByte (p : P) (i : Fin 4096) (b : UInt8) :
    toListLE (setByte p i b) = (toListLE p).set i b :=
  Proofs.Prelude.Sector.Storage.toListLE_setByte p i b

theorem getByte_zero (i : Fin 4096) : getByte (zero : P) i = 0 :=
  Proofs.Prelude.Sector.Storage.getByte_zero i

/-- Converting between representations keeps the bytes. -/
theorem toListLE_convert {Q : Type} [StoragePage Q] [LawfulStoragePage Q] (p : P) :
    toListLE (convert Q p) = toListLE p :=
  Proofs.Prelude.Sector.Storage.toListLE_convert p

theorem getByte_convert {Q : Type} [StoragePage Q] [LawfulStoragePage Q] (p : P) (i : Fin 4096) :
    getByte (convert Q p) i = getByte p i :=
  Proofs.Prelude.Sector.Storage.getByte_convert p i

/-- Converting there and back gives a page with the same bytes. -/
theorem convert_convert_equiv {Q : Type} [StoragePage Q] [LawfulStoragePage Q] (p : P) :
    Equiv (convert P (convert Q p)) p := by
  unfold Equiv; rw [toListLE_convert, toListLE_convert]

theorem ofList?_eq_some {bs : List UInt8} {p : P} (h : ofList? bs = some p) : toListLE p = bs :=
  Proofs.Prelude.Sector.Storage.ofList?_eq_some h

omit [LawfulStoragePage P] in
theorem ofList?_eq_none_iff (bs : List UInt8) : ofList? (P := P) bs = none ↔ bs.length ≠ 4096 :=
  Proofs.Prelude.Sector.Storage.ofList?_eq_none_iff bs

theorem toListLE_ofChunks (c : Fin 4 → Blake3Chunk) :
    toListLE (ofChunks c : P) =
      (c 0).toListLE ++ (c 1).toListLE ++ (c 2).toListLE ++ (c 3).toListLE :=
  Proofs.Prelude.Sector.Storage.toListLE_ofChunks c

@[simp] theorem chunk_ofChunks (c : Fin 4 → Blake3Chunk) (q : Fin 4) :
    chunk (ofChunks c : P) q = c q :=
  Proofs.Prelude.Sector.Storage.chunk_ofChunks c q

/-- Byte `r` of chunk `q` is byte `1024 q + r` of the page. -/
theorem getByte_chunk (p : P) (q : Fin 4) (r : Fin 1024) :
    (chunk p q).getByte r = getByte p ⟨1024 * q.val + r.val, by omega⟩ :=
  Proofs.Prelude.Sector.Storage.getByte_chunk p q r

/-- Pages with the same bytes have the same chunks. -/
theorem chunk_eq_of_equiv {p p' : P} (h : Equiv p p') (q : Fin 4) : chunk p q = chunk p' q := by
  apply Blake3Chunk.toListLE_injective
  rw [toListLE_chunk, toListLE_chunk, show toListLE p = toListLE p' from h]

end Silmaril.StoragePage
