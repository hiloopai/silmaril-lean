module

public import Silmaril.Machine.PageStorage.Lanes.Defs
public import Silmaril.Prelude.Sector.Storage.Thms
import Silmaril.Proofs.Machine.PageStorage.Lanes

/-! # Storage pages as `O256` lane trees: theorems

Byte view, byte access and update, the round trip through lists, the numeric view and chunk
extraction for `LaneTree h`; `LanePage` (`LaneTree 7`) is a lawful `StoragePage`
(`LanePage.instLawfulStoragePage`). Proofs are in `Silmaril.Proofs.Machine.PageStorage.Lanes`.
-/

@[expose] public section

namespace Silmaril.Machine.PageStorage

open Silmaril.Crypto.Blake3

namespace LaneTree

theorem length_toListLE {h : Nat} (t : LaneTree h) : t.toListLE.length = 32 * 2 ^ h :=
  Proofs.Machine.PageStorage.Lanes.length_toListLE t

theorem length_lanes {h : Nat} (t : LaneTree h) : t.lanes.length = 2 ^ h :=
  Proofs.Machine.PageStorage.Lanes.lanes_length t

/-- Lane by lane, little-endian within each lane. -/
theorem toListLE_eq_flatMap {h : Nat} (t : LaneTree h) :
    t.toListLE = t.lanes.flatMap (fun w => KBytes.unpack 32 w.toNat) :=
  Proofs.Machine.PageStorage.Lanes.toListLE_eq_flatMap t

theorem getElem?_toListLE {h : Nat} (t : LaneTree h) (i : Nat) (hi : i < 32 * 2 ^ h) :
    t.toListLE[i]? = some (t.get i) :=
  Proofs.Machine.PageStorage.Lanes.getElem?_toListLE t i hi

theorem get_set_self {h : Nat} (t : LaneTree h) (i : Nat) (hi : i < 32 * 2 ^ h) (b : UInt8) :
    (t.set i b).get i = b :=
  Proofs.Machine.PageStorage.Lanes.get_set_self t i hi b

theorem get_set_of_ne {h : Nat} (t : LaneTree h) (i j : Nat) (hi : i < 32 * 2 ^ h)
    (hj : j < 32 * 2 ^ h) (hij : i ≠ j) (b : UInt8) : (t.set i b).get j = t.get j :=
  Proofs.Machine.PageStorage.Lanes.get_set_of_ne t i j hi hj hij b

theorem toListLE_ofListLE (h : Nat) (bs : List UInt8) (hl : bs.length = 32 * 2 ^ h) :
    (ofListLE h bs).toListLE = bs :=
  Proofs.Machine.PageStorage.Lanes.toListLE_ofListLE h bs hl

theorem toListLE_replicate_zero (h : Nat) :
    (replicate h 0).toListLE = List.replicate (32 * 2 ^ h) 0 :=
  Proofs.Machine.PageStorage.Lanes.toListLE_replicate_zero h

/-- The numeric view is the little-endian value of the bytes. -/
theorem leVal_toListLE {h : Nat} (t : LaneTree h) : KBytes.leVal t.toListLE = t.toNat :=
  Proofs.Machine.PageStorage.Lanes.leVal_toListLE t

theorem toListLE_left {h : Nat} (t : LaneTree (h + 1)) :
    t.left.toListLE = t.toListLE.take (32 * 2 ^ h) :=
  Proofs.Machine.PageStorage.Lanes.toListLE_left t

theorem toListLE_right {h : Nat} (t : LaneTree (h + 1)) :
    t.right.toListLE = t.toListLE.drop (32 * 2 ^ h) :=
  Proofs.Machine.PageStorage.Lanes.toListLE_right t

end LaneTree

namespace LanePage

theorem toListLE_quarter (p : LanePage) (q : Fin 4) :
    (quarter p q).toListLE = (p.toListLE.drop (1024 * q.val)).take 1024 :=
  Proofs.Machine.PageStorage.Lanes.toListLE_quarter p q

/-- Packing the chunk's lanes as a number is reading its bytes. -/
theorem chunk_eq (p : LanePage) (q : Fin 4) :
    chunk p q = Blake3Chunk.ofListLE (quarter p q).toListLE :=
  Proofs.Machine.PageStorage.Lanes.chunk_eq p q

theorem toListLE_chunk (p : LanePage) (q : Fin 4) :
    (chunk p q).toListLE = (p.toListLE.drop (1024 * q.val)).take 1024 :=
  Proofs.Machine.PageStorage.Lanes.toListLE_chunk p q

instance instLawfulStoragePage : LawfulStoragePage LanePage where
  length_toListLE p := LaneTree.length_toListLE p
  getElem?_toListLE p i := LaneTree.getElem?_toListLE p i.val i.isLt
  getByte_setByte_self p i b := LaneTree.get_set_self p i.val i.isLt b
  getByte_setByte_of_ne p i j h b :=
    LaneTree.get_set_of_ne p i.val j.val i.isLt j.isLt (fun e => h (Fin.ext e)) b
  toListLE_ofListLE bs h := LaneTree.toListLE_ofListLE 7 bs h
  toListLE_zero := LaneTree.toListLE_replicate_zero 7
  toListLE_chunk := toListLE_chunk

end LanePage

end Silmaril.Machine.PageStorage
