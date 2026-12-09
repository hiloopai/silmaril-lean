module

public import Silmaril.Crypto.Blake3.O256.Packed.Defs
public import Silmaril.Crypto.Blake3.O256.Thms
public import Silmaril.Prelude.PackedNat.Thms
import Init.Data.BitVec.Lemmas

/-! Proofs for `Silmaril.Crypto.Blake3.O256.Packed.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.O256.Packed

open Silmaril Silmaril.Crypto.Blake3

theorem toNat_word (o : O256) (i : Nat) : (o.word i).toNat = (o.toPacked.getLane 32 i).val := by
  rw [PackedNat.val_getLane, O256.word, UInt32.toNat_ofBitVec, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem getLane_toPacked (cv : CV) (i : Fin 8) : (cv.toPacked.getLane 32 i).val = cv[i].toNat := by
  rw [CV.toPacked, ← toNat_word]
  have e := congrArg (fun v : CV => v[i.val]) (O256.toCV_toO256 cv)
  simp only [O256.toCV, Vector.getElem_ofFn] at e
  exact congrArg UInt32.toNat e

end Silmaril.Proofs.Crypto.Blake3.O256.Packed
