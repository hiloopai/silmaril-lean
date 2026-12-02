module

public import Silmaril.Prelude.Sector.Chunk.Defs
import Silmaril.Proofs.Prelude.Sector.Page
import Silmaril.Proofs.Prelude.Sector.Digits

/-! Proofs for `Silmaril.Prelude.Sector.Chunk.Thms`. -/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Proofs.Prelude.Sector.Chunk

open Silmaril Silmaril.KBytes

theorem getElem?_toListLE (c : Blake3Chunk) (i : Fin 1024) :
    c.toListLE[i.val]? = some (c.getByte i) := by
  rw [List.getElem?_eq_getElem (by rw [Page.length_toListLE]; exact i.isLt),
    Page.getByte_eq_getElem]

theorem toListLE_ofListLE (bs : List UInt8) (h : bs.length = 1024) :
    (Blake3Chunk.ofListLE bs).toListLE = bs := by
  rw [Blake3Chunk.ofListLE, Page.toListLE_ofNatWrap, ← h, unpack_leVal]

theorem toListLE_injective {c d : Blake3Chunk} (h : c.toListLE = d.toListLE) : c = d := by
  rw [← Page.ofNatWrap_toNat c, ← Page.ofNatWrap_toNat d, Page.toNat_eq_leVal,
    Page.toNat_eq_leVal, h]

theorem ofListLE_toListLE (c : Blake3Chunk) : Blake3Chunk.ofListLE c.toListLE = c :=
  toListLE_injective (toListLE_ofListLE _ (Page.length_toListLE c))

theorem unpack_zero : ∀ k, unpack k 0 = List.replicate k 0
  | 0 => rfl
  | k + 1 => by rw [unpack, Nat.zero_div, unpack_zero k]; rfl

theorem toListLE_zero : Blake3Page.zero.toListLE = List.replicate 1024 0 := by
  rw [Page.toListLE_eq_unpack, show Blake3Page.zero.toNat = 0 from rfl, unpack_zero]

end Silmaril.Proofs.Prelude.Sector.Chunk
