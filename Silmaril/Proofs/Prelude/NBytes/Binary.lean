module

public import Silmaril.Prelude.NBytes.Binary.Defs
import Silmaril.Prelude.NBytes.Thms
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Prelude.NTree.Thms
import Init.Data.List.Lemmas

/-! Proof helpers for `Silmaril.NBytes.Binary`.
Imported (non-publicly) by `Silmaril.Prelude.NBytes.Binary.Thms`. -/

public section
namespace Silmaril.Proofs.Prelude.NBytes.Binary

open Silmaril Silmaril.NBytes Silmaril.NTree Silmaril.KBytes

/-! ## `toKBytes` fold helpers -/

/-- Folding single-byte leaves over a byte list accumulates the length. -/
private theorem foldl_leaf1_len (bs : List Nat) (init : KBytes) :
    (bs.foldl (fun acc b => acc ++ KBytes.leaf 1 b) init).len =
    init.len + bs.length := by
  induction bs generalizing init with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have happ : (init ++ KBytes.leaf 1 b).len = init.len + 1 := by
      show (KBytes.node (init.len + KBytes.len (KBytes.leaf 1 b)) init (KBytes.leaf 1 b)).len =
        init.len + 1
      simp [KBytes.len]
    rw [ih, happ]; omega

/-- Appending a single-byte leaf preserves `wf`. -/
private theorem append_leaf1_wf (init : KBytes) (b : Nat) :
    (init ++ KBytes.leaf 1 b).wf = init.wf := by
  show (KBytes.node (init.len + KBytes.len (KBytes.leaf 1 b)) init (KBytes.leaf 1 b)).wf =
    init.wf
  simp [KBytes.wf, KBytes.len]

/-- Folding single-byte leaves over a byte list preserves `wf`. -/
private theorem foldl_leaf1_wf (bs : List Nat) (init : KBytes) (hwf : init.wf = true) :
    (bs.foldl (fun acc b => acc ++ KBytes.leaf 1 b) init).wf = true := by
  induction bs generalizing init with
  | nil => exact hwf
  | cons b rest ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [append_leaf1_wf]
    exact hwf

/-- Folding single-byte leaves over a byte list gives the joined `unpack 1` list. -/
private theorem foldl_leaf1_toList (bs : List Nat) (init : KBytes) :
    (bs.foldl (fun acc b => acc ++ KBytes.leaf 1 b) init).toList =
    init.toList ++ bs.map (fun b => UInt8.ofNat b) := by
  induction bs generalizing init with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    have happ : (init ++ KBytes.leaf 1 b).toList = init.toList ++ [UInt8.ofNat b] := by
      show (KBytes.node (init.len + KBytes.len (KBytes.leaf 1 b)) init (KBytes.leaf 1 b)).toList =
        init.toList ++ [UInt8.ofNat b]
      simp [KBytes.toList, KBytes.unpack]
    rw [happ]; simp [List.append_assoc]

/-! ## `toKBytes` theorems -/

/-- `(toKBytes t).len = t.toList.length`. -/
theorem toKBytes_len_eq (t : NBytes) :
    (toKBytes t).len = t.toList.length := by
  simp only [NBytes.toKBytes]
  rw [foldl_leaf1_len]
  simp [KBytes.empty, KBytes.len]

/-- `(toKBytes t).wf = true`. -/
theorem toKBytes_wf (t : NBytes) : (NBytes.toKBytes t).wf = true :=
  foldl_leaf1_wf t.toList KBytes.empty rfl

/-- `(toKBytes t).toList = t.toList.map UInt8.ofNat`. -/
theorem toKBytes_toList_eq (t : NBytes) :
    (toKBytes t).toList = t.toList.map (fun b => UInt8.ofNat b) := by
  simp only [NBytes.toKBytes]
  rw [foldl_leaf1_toList]
  simp [KBytes.empty, KBytes.toList, KBytes.unpack]

/-! ## `ofKBytes` helpers -/

private theorem map_ofNat_toNat : ∀ xs : List UInt8,
    xs.map (fun b => UInt8.ofNat b.toNat) = xs
  | [] => rfl
  | b :: bs => by simp

/-- `(NBytes.leafBytes (NBytes.rawPayload n v)).map UInt8.ofNat = KBytes.unpack n v`.
    Both are the `n` little-endian bytes of `v`; `leafBytes` stores them as `Nat`,
    `unpack` stores them as `UInt8`. The `% 256` in `leafBytes` and the implicit mod in
    `UInt8.ofNat` agree. -/
private theorem leafBytes_map_ofNat : ∀ (n v : Nat),
    (NBytes.leafBytes (NBytes.rawPayload n v)).map UInt8.ofNat = KBytes.unpack n v
  | 0, v => by
    rw [NBytes.rawPayload_leafBytes]
    simp [Function.comp_def]
  | n + 1, v => by
    rw [NBytes.rawPayload_leafBytes, List.map_map]
    simp [Function.comp_def]

/-! ## `ofKBytes` theorems -/

/-- Unconditional denotation bridge: `(ofKBytes kb).toList.map UInt8.ofNat = kb.toList`.
    Holds even for structurally malformed `kb` (e.g., `KBytes.node 999 (.leaf 1 0) (.leaf 1 0)`
    has the same 2-byte stream after conversion). -/
theorem toList_ofKBytes_eq : ∀ kb : KBytes,
    (NBytes.ofKBytes kb).toList.map UInt8.ofNat = kb.toList
  | .leaf n v => by
    -- (ofKBytes (.leaf n v)).toList = NBytes.toList (NTree.leaf (n, v)) = NBytes.leafBytes (n, v)
    -- kb.toList = KBytes.unpack n v; both sides agree via leafBytes_map_ofNat
    show (NBytes.leafBytes (NBytes.rawPayload n v)).map UInt8.ofNat = KBytes.unpack n v
    exact leafBytes_map_ofNat n v
  | .node _ l r => by
    -- Unfold NBytes.toList in IH first so both sides match the goal's form
    have hl := toList_ofKBytes_eq l
    have hr := toList_ofKBytes_eq r
    simp only [NBytes.toList] at hl hr
    simp only [NBytes.ofKBytes, NBytes.toList, NTree.toList_branch_eq,
      NTree.toListChildren_cons_eq, NTree.toListChildren_nil_eq, List.append_nil,
      KBytes.toList, List.map_append]
    rw [hl, hr]

/-- `(ofKBytes kb).wf = true`. -/
theorem ofKBytes_wf : ∀ kb : KBytes, (NBytes.ofKBytes kb).wf = true
  | .leaf _ _ => rfl
  | .node _ l r => by
    simp only [NBytes.ofKBytes]
    rw [NBytes.wf_branch]
    have hl : (NBytes.ofKBytes l).wf = true := ofKBytes_wf l
    have hr : (NBytes.ofKBytes r).wf = true := ofKBytes_wf r
    refine ⟨by simp, by simp, ?_⟩
    rw [NTree.wfChildren_cons NBytes.byteLeafSize (NBytes.ofKBytes l)
      [NBytes.ofKBytes r] (NBytes.ofKBytes l).byteLen [(NBytes.ofKBytes r).byteLen]]
    exact ⟨hl, NBytes.byteLen_eq_measure hl,
      by rw [NTree.wfChildren_cons NBytes.byteLeafSize (NBytes.ofKBytes r) []
              (NBytes.ofKBytes r).byteLen []]
         exact ⟨hr, NBytes.byteLen_eq_measure hr, rfl⟩⟩

/-- Unconditional: `(ofKBytes kb).byteLen = kb.toList.length`.
    Holds for all `kb`, including malformed nodes where `kb.len ≠ kb.toList.length`.
    Proof: (ofKBytes kb) is well-formed (ofKBytes_wf), so byteLen = toList.length;
    toList_ofKBytes_eq gives a length-preserving bijection to kb.toList. -/
theorem ofKBytes_byteLen_toList (kb : KBytes) :
    (NBytes.ofKBytes kb).byteLen = kb.toList.length := by
  rw [← NBytes.toList_length (ofKBytes_wf kb)]
  have h := congrArg List.length (toList_ofKBytes_eq kb)
  rwa [List.length_map] at h

/-- Conditional: `(ofKBytes kb).byteLen = kb.len` when `kb.wf = true`.
    For malformed `kb` this is false; e.g., `KBytes.node 999 (.leaf 1 0) (.leaf 1 0)` has
    `kb.len = 999` but `(ofKBytes kb).byteLen = 2`. -/
theorem ofKBytes_byteLen_wf {kb : KBytes} (hwf : kb.wf = true) :
    (NBytes.ofKBytes kb).byteLen = kb.len :=
  (ofKBytes_byteLen_toList kb).trans (KBytes.length_toList kb hwf)

/-! ## `flatByteBranch` theorems -/

/-- `(List.replicate n 1).sum = n`. -/
theorem sum_replicate_one (n : Nat) : (List.replicate n 1).sum = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.sum_cons, ih]; omega

/-- A flat branch of single-byte leaves is well-formed. -/
theorem wf_flatByteBranch (bs : List Nat) : (NBytes.flatByteBranch bs).wf = true := by
  show NBytes.wf (NTree.branch (bs.map (fun b => NTree.leaf (NBytes.rawPayload 1 b)))
    (List.replicate bs.length 1) bs.length) = true
  rw [NBytes.wf_branch]
  refine ⟨by simp, sum_replicate_one bs.length, ?_⟩
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [NTree.wfChildren_cons NBytes.byteLeafSize (NTree.leaf (NBytes.rawPayload 1 b))
      (rest.map (fun b => NTree.leaf (NBytes.rawPayload 1 b))) 1 (List.replicate rest.length 1)]
    exact ⟨NTree.wf_leaf_eq _ _, by rfl, ih⟩

/-- `(flatByteBranch bs).toList = bs.map (· % 256)`. -/
theorem toList_flatByteBranch (bs : List Nat) :
    (NBytes.flatByteBranch bs).toList = bs.map (· % 256) := by
  simp only [NBytes.flatByteBranch, NBytes.toList, NTree.toList_branch_eq]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, NTree.toListChildren_cons_eq, NTree.toList_leaf_eq,
      NBytes.leafBytes]
    change NBytes.leafBytes (NBytes.rawPayload 1 b) ++ _ = _
    rw [NBytes.rawPayload_leafBytes]
    simp [KBytes.unpack, ih]

/-- `(flatByteBranch bs).byteLen = bs.length`. -/
theorem byteLen_flatByteBranch (bs : List Nat) :
    (NBytes.flatByteBranch bs).byteLen = bs.length := by
  rw [← NBytes.toList_length (wf_flatByteBranch bs), toList_flatByteBranch, List.length_map]

end Silmaril.Proofs.Prelude.NBytes.Binary
