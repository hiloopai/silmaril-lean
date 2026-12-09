module

public import Silmaril.Prelude.Sector.Chunk.Defs
public import Silmaril.Prelude.Sector.Page.Thms
import Silmaril.Proofs.Prelude.Sector.Chunk

/-! # BLAKE3 chunks: theorems

All `Blake3Page` theorems apply to `Blake3Chunk`. This header adds the list-level facts the
4096-byte storage pages use. Proofs are in `Silmaril.Proofs.Prelude.Sector.Chunk`.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Blake3Chunk

theorem getElem?_toListLE (c : Blake3Chunk) (i : Fin 1024) :
    c.toListLE[i.val]? = some (c.getByte i) :=
  Proofs.Prelude.Sector.Chunk.getElem?_toListLE c i

theorem toListLE_ofListLE (bs : List UInt8) (h : bs.length = 1024) :
    (ofListLE bs).toListLE = bs :=
  Proofs.Prelude.Sector.Chunk.toListLE_ofListLE bs h

@[simp] theorem ofListLE_toListLE (c : Blake3Chunk) : ofListLE c.toListLE = c :=
  Proofs.Prelude.Sector.Chunk.ofListLE_toListLE c

/-- A chunk is determined by its bytes. -/
theorem toListLE_injective {c d : Blake3Chunk} (h : c.toListLE = d.toListLE) : c = d :=
  Proofs.Prelude.Sector.Chunk.toListLE_injective h

theorem toListLE_zero : Blake3Page.zero.toListLE = List.replicate 1024 0 :=
  Proofs.Prelude.Sector.Chunk.toListLE_zero

end Silmaril.Blake3Chunk
