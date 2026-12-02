module

public import Silmaril.Crypto.Blake3.O256.Packed.Defs
public import Silmaril.Crypto.Blake3.O256.Thms
public import Silmaril.Prelude.PackedNat.Thms
import Silmaril.Proofs.Crypto.Blake3.O256.Packed

/-! # 256-bit BLAKE3 values as packed numbers: theorems

`O256 ↔ Packed256` and `CV ↔ Packed256` are bijections that keep the number, and word `i` of a
chaining value is lane `i` of width 32 of its packed value. Proofs are in
`Silmaril.Proofs.Crypto.Blake3.O256.Packed`.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3

@[simp] theorem O256.val_toPacked (o : O256) : o.toPacked.val = o.toNat := rfl

@[simp] theorem O256.toNat_ofPacked (x : Packed256) : (O256.ofPacked x).toNat = x.val := rfl

@[simp] theorem O256.ofPacked_toPacked (o : O256) : O256.ofPacked o.toPacked = o := rfl

@[simp] theorem O256.toPacked_ofPacked (x : Packed256) : (O256.ofPacked x).toPacked = x := rfl

/-- Word `i` of a 256-bit value is lane `i` of width 32 of its packed value. -/
theorem O256.toNat_word (o : O256) (i : Nat) : (o.word i).toNat = (o.toPacked.getLane 32 i).val :=
  Proofs.Crypto.Blake3.O256.Packed.toNat_word o i

@[simp] theorem CV.ofPacked_toPacked (cv : CV) : CV.ofPacked (CV.toPacked cv) = cv :=
  O256.toCV_toO256 cv

@[simp] theorem CV.toPacked_ofPacked (x : Packed256) : CV.toPacked (CV.ofPacked x) = x := by
  rw [CV.toPacked, CV.ofPacked, CV.toO256_toCV]; rfl

/-- Word `i` of a chaining value is lane `i` of width 32 of its packed value. -/
theorem CV.getLane_toPacked (cv : CV) (i : Fin 8) :
    ((CV.toPacked cv).getLane 32 i).val = cv[i].toNat :=
  Proofs.Crypto.Blake3.O256.Packed.getLane_toPacked cv i

end Silmaril.Crypto.Blake3
