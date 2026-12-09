module

public import Silmaril.Crypto.Blake3.O256.Defs
import Init.Data.BitVec.Lemmas

public section

namespace Silmaril.Proofs.Crypto.Blake3.O256

open Silmaril.Crypto.Blake3

theorem toCV_toO256 (cv : CV) : (CV.toO256 cv).toCV = cv := by
  apply Vector.ext
  intro i hi
  simp only [O256.toCV, Vector.getElem_ofFn, O256.word]
  apply UInt32.toBitVec_inj.mp
  have : i < 8 := hi
  unfold CV.toO256
  interval_cases i <;>
  · repeat (first
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)])
    simp

theorem toO256_toCV (o : O256) : CV.toO256 o.toCV = o := by
  simp only [CV.toO256, O256.toCV, O256.word, Vector.getElem_ofFn, UInt32.toBitVec_ofBitVec]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

end Silmaril.Proofs.Crypto.Blake3.O256
