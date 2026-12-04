module

public import Silmaril.Prelude.NBytes.Defs
import Silmaril.Prelude.NTree.Thms
import Init.Omega

/-! Proof helpers for `Silmaril.NBytes`.  Imported (non-publicly) by `Thms.lean`. -/

public section
namespace Silmaril.Proofs.Prelude.NBytes

open Silmaril Silmaril.NBytes Silmaril.NTree

/-! ## wf and byteLen -/

theorem wf_leaf_eq (payload : Sigma PackedBytes) :
    NBytes.wf (NTree.leaf payload) = true := rfl

theorem wf_branch_iff (cs : List NBytes) (csz : List Nat) (tot : Nat) :
    NBytes.wf (NTree.branch cs csz tot) = true ↔
    cs.length = csz.length ∧ csz.sum = tot ∧
    NTree.wfChildren NBytes.byteLeafSize cs csz = true :=
  NTree.wf_branch NBytes.byteLeafSize cs csz tot

theorem byteLen_eq_byteMeasure_of_wf {t : NBytes} (hwf : t.wf = true) :
    t.byteLen = t.byteMeasure := by
  match t with
  | NTree.leaf payload => rfl
  | NTree.branch cs csz tot =>
    rw [wf_branch_iff] at hwf
    obtain ⟨_, hsum, hwfc⟩ := hwf
    simp only [NBytes.byteLen, NBytes.byteMeasure, NTree.measure]
    rw [← hsum]
    exact (NTree.wfChildren_measureList_eq hwfc).symm

/-! ## leafGet agrees with leafBytes -/

/-- `leafGet b p = (leafBytes p)[b]?`: the byte lookup matches the denotation. -/
theorem leafGet_eq (b : Nat) (p : Sigma PackedBytes) :
    NBytes.leafGet b p = (NBytes.leafBytes p)[b]? := by
  rcases p with ⟨len, bytes⟩
  by_cases h : b < len
  · simpa [NBytes.leafGet, NBytes.leafBytes, PackedBytes.get?, h] using
      (congrArg (Option.map UInt8.toNat) (PackedBytes.get?_toList bytes b)).symm
  · simp [NBytes.leafGet, NBytes.leafBytes, h]

/-! ## toList length -/

/-- For well-formed byte trees, `toList t` has `t.byteLen` entries. -/
theorem toList_length_wf {t : NBytes} (hwf : t.wf = true) :
    t.toList.length = t.byteLen := by
  have hlen := NTree.toList_length_eq
    (leafSize := NBytes.byteLeafSize)
    (leafItems := NBytes.leafBytes)
    (by intro payload; exact leafBytes_length payload)
    hwf
  -- hlen : (NTree.toList leafBytes t).length = NTree.measure byteLeafSize t
  -- t.toList is definitionally NTree.toList leafBytes t, so exact handles it
  exact hlen.trans (byteLen_eq_byteMeasure_of_wf hwf).symm

/-! ## get? specification -/

/-- **Routing is correct**: `get? t b = (toList t)[b]?` for well-formed byte trees.
    Uses cached byte lengths for routing; no flattening. -/
theorem get?_eq_toList {t : NBytes} (hwf : t.wf = true) (b : Nat) :
    t.get? b = t.toList[b]? :=
  NTree.get?_spec
    (leafSize := NBytes.byteLeafSize)
    (leafItems := NBytes.leafBytes)
    (by intro payload; exact leafBytes_length payload)
    (fun b p => leafGet_eq b p)
    hwf b

end Silmaril.Proofs.Prelude.NBytes
