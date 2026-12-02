module

public import Silmaril.Prelude.Sector.Storage.Defs
public import Silmaril.Prelude.Sector.Chunk.Thms
import Init.Omega

/-! Proofs for `Silmaril.Prelude.Sector.Storage.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.Sector.Storage

open Silmaril Silmaril.StoragePage Silmaril.LawfulStoragePage

variable {P : Type} [StoragePage P] [LawfulStoragePage P]

theorem getElem_toListLE (p : P) (i : Nat) (h : i < (toListLE p).length) :
    (toListLE p)[i] = getByte p ⟨i, by rwa [length_toListLE] at h⟩ := by
  have := getElem?_toListLE p ⟨i, by rwa [length_toListLE] at h⟩
  rw [List.getElem?_eq_getElem h] at this
  exact Option.some.inj this

theorem equiv_iff_getByte (p q : P) : Equiv p q ↔ ∀ i, getByte p i = getByte q i := by
  constructor
  · intro h i
    have hp := getElem?_toListLE p i
    rw [show toListLE p = toListLE q from h, getElem?_toListLE] at hp
    exact (Option.some.inj hp).symm
  · intro h
    apply List.ext_getElem (by rw [length_toListLE, length_toListLE])
    intro j h1 h2
    rw [getElem_toListLE, getElem_toListLE, h]

theorem toListLE_setByte (p : P) (i : Fin 4096) (b : UInt8) :
    toListLE (setByte p i b) = (toListLE p).set i b := by
  apply List.ext_getElem (by rw [List.length_set, length_toListLE, length_toListLE])
  intro j h1 h2
  rw [getElem_toListLE, List.getElem_set]
  split
  · rename_i e
    have : i = ⟨j, by rwa [length_toListLE] at h1⟩ := Fin.ext e
    rw [← this]; exact getByte_setByte_self p _ b
  · rename_i e
    rw [getElem_toListLE]
    exact getByte_setByte_of_ne p (fun h => e (congrArg Fin.val h)) b

theorem getByte_zero (i : Fin 4096) : getByte (zero : P) i = 0 := by
  have := getElem?_toListLE (zero : P) i
  rw [toListLE_zero, List.getElem?_replicate,
    ite_eq_left_iff.mpr (fun h => absurd i.isLt h)] at this
  exact (Option.some.inj this).symm

theorem toListLE_convert {Q : Type} [StoragePage Q] [LawfulStoragePage Q] (p : P) :
    toListLE (convert Q p) = toListLE p :=
  toListLE_ofListLE _ (length_toListLE p)

theorem getByte_convert {Q : Type} [StoragePage Q] [LawfulStoragePage Q] (p : P) (i : Fin 4096) :
    getByte (convert Q p) i = getByte p i := by
  have h := getElem?_toListLE (convert Q p) i
  rw [toListLE_convert, getElem?_toListLE] at h
  exact (Option.some.inj h).symm

theorem ofList?_eq_some {bs : List UInt8} {p : P} (h : ofList? bs = some p) :
    toListLE p = bs := by
  unfold ofList? at h
  split at h
  · rename_i hl; cases h; exact toListLE_ofListLE bs hl
  · cases h

omit [LawfulStoragePage P] in
theorem ofList?_eq_none_iff (bs : List UInt8) :
    ofList? (P := P) bs = none ↔ bs.length ≠ 4096 := by
  unfold ofList?
  split <;> simp_all

theorem toListLE_ofChunks (c : Fin 4 → Blake3Chunk) :
    toListLE (ofChunks c : P) =
      (c 0).toListLE ++ (c 1).toListLE ++ (c 2).toListLE ++ (c 3).toListLE :=
  toListLE_ofListLE _ (by simp [Blake3Page.length_toListLE])

theorem chunk_ofChunks (c : Fin 4 → Blake3Chunk) (q : Fin 4) :
    chunk (ofChunks c : P) q = c q := by
  apply Blake3Chunk.toListLE_injective
  rw [toListLE_chunk, toListLE_ofChunks]
  have l0 := Blake3Page.length_toListLE (c 0)
  have l1 := Blake3Page.length_toListLE (c 1)
  have l2 := Blake3Page.length_toListLE (c 2)
  have l3 := Blake3Page.length_toListLE (c 3)
  simp only [List.append_assoc]
  match q with
  | ⟨0, _⟩ => exact List.take_left' l0
  | ⟨1, _⟩ => rw [show 1024 * 1 = 1024 from rfl, List.drop_left' l0, List.take_left' l1]; rfl
  | ⟨2, _⟩ =>
    rw [show 1024 * 2 = 1024 + 1024 from rfl, ← List.drop_drop, List.drop_left' l0,
      List.drop_left' l1, List.take_left' l2]; rfl
  | ⟨3, _⟩ =>
    rw [show 1024 * 3 = 1024 + (1024 + 1024) from rfl, ← List.drop_drop, ← List.drop_drop,
      List.drop_left' l0, List.drop_left' l1, List.drop_left' l2,
      List.take_of_length_le (by rw [l3]; exact Nat.le_refl _)]; rfl

theorem getByte_chunk (p : P) (q : Fin 4) (r : Fin 1024) :
    (chunk p q).getByte r = getByte p ⟨1024 * q.val + r.val, by omega⟩ := by
  have h := Blake3Chunk.getElem?_toListLE (chunk p q) r
  rw [toListLE_chunk, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd r.isLt h),
    List.getElem?_drop,
    getElem?_toListLE p ⟨1024 * q.val + r.val, by omega⟩] at h
  exact (Option.some.inj h).symm

end Silmaril.Proofs.Prelude.Sector.Storage
