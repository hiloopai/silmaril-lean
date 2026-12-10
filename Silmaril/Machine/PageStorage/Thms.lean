module

public import Silmaril.Machine.PageStorage.Defs
public import Silmaril.Machine.Page.Thms
public import Silmaril.Prelude.Sector.ChunkPage.Thms
public import Silmaril.Prelude.Sector.Storage.Thms
import Silmaril.Proofs.Machine.PageStorage.Page

/-! # `Machine.Page` trees as storage pages: theorems

The byte view of a height-`h` page agrees with `Page.read`, `ofListLE` and `toListLE` round-trip
on lists of `2 ^ h` bytes, `mkBranch`, `left` and `right` are append, take and drop, and
`Page 12` is a lawful `StoragePage` (`instLawfulStoragePage`). Proofs are in
`Silmaril.Proofs.Machine.PageStorage.Page`.
-/

@[expose] public section

namespace Silmaril.Machine.PageStorage

open Silmaril.Machine.Page

theorem length_toListLE {h : Nat} (p : Page h) : (toListLE p).length = 2 ^ h :=
  Proofs.Machine.PageStorage.length_toListLE p

/-- The byte view agrees with `Page.read`. -/
theorem getElem?_toListLE {h : Nat} (p : Page h) (i : Nat) (hi : i < 2 ^ h) :
    (toListLE p)[i]? = some (p.read i) :=
  Proofs.Machine.PageStorage.getElem?_toListLE p i hi

theorem toListLE_mkBranch {h : Nat} (l r : Page h) :
    toListLE (Page.mkBranch l r) = toListLE l ++ toListLE r :=
  Proofs.Machine.PageStorage.toListLE_mkBranch l r

theorem toListLE_ofListLE (h : Nat) (bs : List UInt8) (hl : bs.length = 2 ^ h) :
    toListLE (ofListLE h bs) = bs :=
  Proofs.Machine.PageStorage.toListLE_ofListLE h bs hl

theorem toListLE_left {h : Nat} (p : Page (h + 1)) :
    toListLE p.left = (toListLE p).take (2 ^ h) :=
  Proofs.Machine.PageStorage.toListLE_left p

theorem toListLE_right {h : Nat} (p : Page (h + 1)) :
    toListLE p.right = (toListLE p).drop (2 ^ h) :=
  Proofs.Machine.PageStorage.toListLE_right p

/-- The quarter for chunk `q` holds bytes `[1024 q, 1024 q + 1024)`. -/
theorem toListLE_quarter (p : Page 12) (q : Fin 4) :
    toListLE (quarter p q) = ((toListLE p).drop (1024 * q.val)).take 1024 :=
  Proofs.Machine.PageStorage.toListLE_quarter p q

theorem toListLE_chunk (p : Page 12) (q : Fin 4) :
    (chunk p q).toListLE = ((toListLE p).drop (1024 * q.val)).take 1024 :=
  Proofs.Machine.PageStorage.toListLE_chunk p q

instance instLawfulStoragePage : LawfulStoragePage (Page 12) where
  length_toListLE p := length_toListLE p
  getElem?_toListLE p i := getElem?_toListLE p i.val i.isLt
  getByte_setByte_self p i b := read_update_eq p i.val i.isLt b
  getByte_setByte_of_ne p i j h b :=
    read_update_ne p i.val j.val i.isLt j.isLt (fun e => h (Fin.ext e)) b
  toListLE_ofListLE bs h := toListLE_ofListLE 12 bs h
  toListLE_zero := rfl
  toListLE_chunk := toListLE_chunk

/-- Converting a compressed 4096-byte page to `ChunkPage` preserves every byte lookup. -/
theorem getByte_convert_chunkPage (p : Page 12) (i : Fin 4096) :
    StoragePage.getByte (StoragePage.convert ChunkPage p) i = p.readFin i := by
  rw [StoragePage.getByte_convert]
  rfl

/-- Sector `k` of the `ChunkPage` conversion reads byte `512 k + r` of the source page. -/
theorem getByte_convert_chunkPage_sector (p : Page 12) (k : Fin 8) (r : Fin 512) :
    ((StoragePage.convert ChunkPage p).sector k).getByte r =
      p.readFin ⟨512 * k.val + r.val, by omega⟩ := by
  rw [ChunkPage.getByte_sector]
  simpa [StoragePage.getByte] using
    getByte_convert_chunkPage p ⟨512 * k.val + r.val, by omega⟩

end Silmaril.Machine.PageStorage
