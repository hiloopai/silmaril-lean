module

public import Silmaril.Prelude.NBytes.Defs
import Silmaril.Prelude.NTree.Thms
import Init.Omega

/-! Proof helpers for `Silmaril.NBytes`.  Imported (non-publicly) by `Thms.lean`. -/

public section
namespace Silmaril.Proofs.Prelude.NBytes

open Silmaril Silmaril.NBytes Silmaril.NTree

/-! ## wf and byteLen -/

theorem wf_leaf_eq (len val : Nat) : NBytes.wf (NTree.leaf (len, val)) = true := rfl

theorem wf_branch_iff (cs : List NBytes) (csz : List Nat) (tot : Nat) :
    NBytes.wf (NTree.branch cs csz tot) = true ↔
    cs.length = csz.length ∧ csz.sum = tot ∧
    NTree.wfChildren NBytes.byteLeafSize cs csz = true :=
  NTree.wf_branch NBytes.byteLeafSize cs csz tot

theorem byteLen_eq_byteMeasure_of_wf {t : NBytes} (hwf : t.wf = true) :
    t.byteLen = t.byteMeasure := by
  match t with
  | NTree.leaf (len, val) => rfl
  | NTree.branch cs csz tot =>
    rw [wf_branch_iff] at hwf
    obtain ⟨_, hsum, hwfc⟩ := hwf
    simp only [NBytes.byteLen, NBytes.byteMeasure, NTree.measure]
    rw [← hsum]
    exact (NTree.wfChildren_measureList_eq hwfc).symm

/-! ## leafGet agrees with leafBytes -/

/-- `leafGet b p = (leafBytes p)[b]?`: the byte lookup matches the denotation. -/
theorem leafGet_eq (b : Nat) (p : Nat × Nat) : NBytes.leafGet b p = (NBytes.leafBytes p)[b]? := by
  rcases p with ⟨len, val⟩
  induction len generalizing b val with
  | zero => simp [NBytes.leafGet, NBytes.leafBytes]
  | succ n ih =>
    cases b with
    | zero =>
      simp [NBytes.leafGet, NBytes.leafBytes]
    | succ k =>
      simp only [NBytes.leafGet, NBytes.leafBytes, List.getElem?_cons_succ, Nat.succ_lt_succ_iff]
      -- LHS: if k < n then some (val / 256^(k+1) % 256) else none
      -- RHS: (leafBytes (n, val/256))[k]? = leafGet k (n, val/256)
      --    = if k < n then some ((val/256) / 256^k % 256) else none
      rw [← ih k (val / 256)]
      simp only [NBytes.leafGet]
      -- Prove by cases on the branch condition; only the `some` branch needs arithmetic
      by_cases h : k < n
      · simp only [ite_eq_left h]; congr 1
        -- val / 256^(k+1) % 256 = val / 256 / 256^k % 256
        have heq : val / 256 ^ (k + 1) = val / 256 / 256 ^ k := by
          rw [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
        rw [heq]
      · simp only [ite_eq_right h]

/-! ## toList length -/

/-- For well-formed byte trees, `toList t` has `t.byteLen` entries. -/
theorem toList_length_wf {t : NBytes} (hwf : t.wf = true) :
    t.toList.length = t.byteLen := by
  have hlen := NTree.toList_length_eq
    (leafSize := NBytes.byteLeafSize)
    (leafItems := NBytes.leafBytes)
    (by intro ⟨len, val⟩; exact leafBytes_length len val)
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
    (by intro ⟨len, val⟩; exact leafBytes_length len val)
    (fun b p => leafGet_eq b p)
    hwf b

end Silmaril.Proofs.Prelude.NBytes
