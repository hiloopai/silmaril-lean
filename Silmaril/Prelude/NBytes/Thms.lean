module

public import Silmaril.Prelude.NBytes.Defs
import Silmaril.Proofs.Prelude.NBytes.Basic

/-! # N-ary byte-sequence storage: theorems

Operations are specified by `NBytes.toList` (the in-order byte stream).
Every theorem here is proved in `Silmaril.Proofs.Prelude.NBytes.Basic`.
-/

@[expose] public section
namespace Silmaril.NBytes

open Silmaril.Proofs.Prelude.NBytes

/-! ## leafBytes -/

/-- Every dependent leaf payload expands to exactly its length. -/
theorem leafBytes_length_eq (payload : NBytes.Payload) :
    (leafBytes payload).length = payload.length :=
  leafBytes_length payload

/-- Raw payload keeps the old low-width modulo value explicitly. -/
theorem rawPayload_val (len val : Nat) :
    (rawPayload len val).val.val = val % 2 ^ (8 * len) := by
  change (PackedNat.ofNatWrap val).val = _
  rw [PackedNat.val_ofNatWrap]
  congr 1

theorem rawPayload_leafBytes (len val : Nat) :
    leafBytes (rawPayload len val) = (KBytes.unpack len val).map UInt8.toNat := by
  unfold leafBytes rawPayload PackedBytes.toList PackedNat.toListLE
  have hpow : (2 : Nat) ^ (8 * len) = 256 ^ len := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [show (8 * len) / 8 = len by omega, PackedNat.val_ofNatWrap, hpow,
    Base256.unpack_mod_pow]

/-! ## wf -/

@[simp] theorem wf_leaf (payload : NBytes.Payload) :
    wf (NTree.leaf payload) = true := rfl

/-- A branch is well-formed iff cached lengths and sums agree with actual byte lengths. -/
theorem wf_branch (cs : List NBytes) (csz : List Nat) (tot : Nat) :
    wf (NTree.branch cs csz tot) = true ↔
    cs.length = csz.length ∧ csz.sum = tot ∧
    NTree.wfChildren byteLeafSize cs csz = true :=
  Proofs.Prelude.NBytes.wf_branch_iff cs csz tot

/-! ## byteLen -/

/-- For well-formed trees, the cached `byteLen` equals the actual `byteMeasure`. -/
theorem byteLen_eq_measure {t : NBytes} (hwf : t.wf = true) :
    t.byteLen = t.byteMeasure :=
  Proofs.Prelude.NBytes.byteLen_eq_byteMeasure_of_wf hwf

/-! ## toList -/

/-- For well-formed byte trees, `toList t` has `t.byteLen` entries. -/
theorem toList_length {t : NBytes} (hwf : t.wf = true) :
    t.toList.length = t.byteLen :=
  Proofs.Prelude.NBytes.toList_length_wf hwf

/-! ## get? specification -/

/-- **Routing is correct**: `get? t b = (toList t)[b]?` for well-formed byte trees.
    Uses cached byte lengths for routing; no flattening. -/
theorem get?_spec {t : NBytes} (hwf : t.wf = true) (b : Nat) :
    t.get? b = t.toList[b]? :=
  Proofs.Prelude.NBytes.get?_eq_toList hwf b

end Silmaril.NBytes
