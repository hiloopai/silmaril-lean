module

public import Silmaril.Prelude.NDualTokens.Defs
import Silmaril.Proofs.Prelude.NDualTokens.Basic
public import Silmaril.Prelude.NTokens.Thms

/-! # Public API for `NDualTokens`

Re-exports key theorems from the proof module.

## Token-axis laws
* `NDualTree.wf_branch` — cache-correctness characterisation for branches.
* `NDualTree.tokenCount_eq_measure` — cached `tokenCount` equals actual count.
* `NDualTree.toList_length` — `toList t` has `t.tokenCount` entries for wf trees.
* `NDualTree.getByToken?_spec` — `getByToken? t k = toList t [k]?` for wf trees.
* `NDualTree.getByToken?_none` — out-of-range token lookups return `none`.

## Byte-axis laws
* `NDualTree.byteSpan_eq_measure` — cached `byteSpan` equals sum of leaf widths.
* `NDualTree.toList_byteSpan` — sum of widths in `toList` equals `byteSpan` for wf trees.
* `NDualTree.getByByte?_spec` — `getByByte? t b = listGetByByte? (toList t) b` for wf trees.
* `NDualTree.getByByte?_none` — out-of-range byte lookups return `none`.

## NDualTokens (well-formed subtype) laws
* `NDualTokens.size_eq` — cached `size` equals `toList.length`.
* `NDualTokens.byteSpan_eq` — cached `byteSpan` equals sum of widths in `toList`.
* `NDualTokens.getByToken?_eq` — lookup by token index agrees with `toList[k]?`.
* `NDualTokens.getByByte?_eq` — lookup by byte offset agrees with `listGetByByte?`.
* `NDualTokens.ofList` — build from a list of (value, width) pairs.
* `NDualTokens.ofNTokens` — lift a token-only tree with an explicit width function.
-/

@[expose] public section
namespace Silmaril

open Silmaril.Proofs.Prelude.NDualTokens

universe u
variable {τ : Type u}

/-! ## NDualTree: well-formedness -/

namespace NDualTree

@[simp] theorem wf_leaf (v : τ) (w : Nat) : wf (leaf v w) = true := rfl

@[simp] theorem wf_empty_eq : (NDualTree.empty (τ := τ)).wf = true := rfl

@[simp] theorem wf_singleton_eq (v : τ) (w : Nat) : (singleton v w).wf = true := rfl

/-- A branch is well-formed iff all caches agree with the actual token counts and byte spans. -/
theorem wf_branch (cs : List (NDualTree τ)) (ct cb : List Nat) (tt tb : Nat) :
    wf (branch cs ct cb tt tb) = true ↔
    cs.length = ct.length ∧ cs.length = cb.length ∧
    ct.sum = tt ∧ cb.sum = tb ∧
    wfChildren cs ct cb = true :=
  wf_branch_iff

/-- `ofFin` produces a well-formed tree when all children are well-formed. -/
theorem wf_ofFin_eq (n : Nat) (children : Fin n → NDualTree τ)
    (hwf : ∀ i, (children i).wf = true) :
    (ofFin n children).wf = true :=
  Proofs.Prelude.NDualTokens.wf_ofFin n children hwf

/-! ## tokenCount and byteSpan -/

/-- For wf trees, cached `tokenCount` equals actual `tokenMeasure`. -/
theorem tokenCount_eq_measure {t : NDualTree τ} (hwf : t.wf = true) :
    t.tokenCount = t.tokenMeasure :=
  (tokenMeasure_eq_tokenCount_of_wf hwf).symm

/-- For wf trees, cached `byteSpan` equals actual `byteMeasure`. -/
theorem byteSpan_eq_measure {t : NDualTree τ} (hwf : t.wf = true) :
    t.byteSpan = t.byteMeasure :=
  (byteMeasure_eq_byteSpan_of_wf hwf).symm

/-! ## toList -/

@[simp] theorem toList_leaf_eq (v : τ) (w : Nat) : toList (leaf v w) = [(v, w)] := rfl

@[simp] theorem toList_empty_eq : toList (NDualTree.empty (τ := τ)) = [] := rfl

@[simp] theorem toList_singleton_eq (v : τ) (w : Nat) :
    toList (singleton v w) = [(v, w)] := rfl

/-- For wf trees, `toList t` has `t.tokenCount` entries. -/
theorem toList_length {t : NDualTree τ} (hwf : t.wf = true) :
    (toList t).length = t.tokenCount :=
  toList_length_eq_tokenCount_of_wf hwf

/-- For wf trees, sum of widths in `toList` equals the cached `byteSpan`. -/
theorem toList_byteSpan {t : NDualTree τ} (hwf : t.wf = true) :
    ((toList t).map Prod.snd).sum = t.byteSpan :=
  toList_map_snd_sum_eq_byteSpan_of_wf hwf

/-! ## getByToken? -/

/-- **Token-index law**: `getByToken? t k = (toList t)[k]?` for wf trees.
    Uses cached token counts for routing; never flattens the tree. -/
theorem getByToken?_spec {t : NDualTree τ} (hwf : t.wf = true) (k : Nat) :
    getByToken? t k = (toList t)[k]? :=
  Proofs.Prelude.NDualTokens.getByToken?_spec hwf k

/-- Token lookups beyond `tokenCount` return `none`. -/
theorem getByToken?_none {t : NDualTree τ} (hwf : t.wf = true) {k : Nat}
    (hk : t.tokenCount ≤ k) : getByToken? t k = none :=
  getByToken?_none_of_ge hwf hk

/-! ## listGetByByte? -/

/-- Miss when offset ≥ total byte span of the list. -/
theorem listGetByByte?_none_eq {items : List (τ × Nat)} {offset : Nat}
    (h : (items.map Prod.snd).sum ≤ offset) :
    NDualTokens.listGetByByte? items offset = none :=
  listGetByByte?_none h

/-! ## getByByte? -/

/-- **Byte-index law**: `getByByte? t b = listGetByByte? (toList t) b` for wf trees.
    Zero-width tokens are transparent (skipped).  Uses cached byte spans for routing. -/
theorem getByByte?_spec {t : NDualTree τ} (hwf : t.wf = true) (b : Nat) :
    getByByte? t b = NDualTokens.listGetByByte? (toList t) b :=
  Proofs.Prelude.NDualTokens.getByByte?_spec hwf b

/-- Byte lookups beyond `byteSpan` return `none`. -/
theorem getByByte?_none {t : NDualTree τ} (hwf : t.wf = true) {b : Nat}
    (hb : t.byteSpan ≤ b) : getByByte? t b = none :=
  getByByte?_none_of_ge hwf hb

end NDualTree

/-! ## NDualTokens: well-formed subtype laws -/

namespace NDualTokens

/-- The cached `size` (token count) equals `toList.length`. -/
theorem size_eq (ts : NDualTokens τ) : ts.size = ts.toList.length :=
  (NDualTree.toList_length ts.property).symm

/-- The cached `byteSpan` equals the sum of widths in `toList`. -/
theorem byteSpan_eq (ts : NDualTokens τ) :
    ts.byteSpan = (ts.toList.map Prod.snd).sum :=
  (NDualTree.toList_byteSpan ts.property).symm

/-- **Token-index law**: lookup agrees with `toList[k]?`. -/
theorem getByToken?_eq (ts : NDualTokens τ) (k : Nat) :
    ts.getByToken? k = ts.toList[k]? :=
  NDualTree.getByToken?_spec ts.property k

/-- **Byte-index law**: lookup agrees with `listGetByByte?` on the denotation.
    Zero-width tokens are transparent to byte lookup. -/
theorem getByByte?_eq (ts : NDualTokens τ) (b : Nat) :
    ts.getByByte? b = listGetByByte? ts.toList b :=
  NDualTree.getByByte?_spec ts.property b

/-- Extensionality: two `NDualTokens` with equal underlying trees are equal. -/
theorem ext {a b : NDualTokens τ} (h : a.val = b.val) : a = b :=
  Subtype.ext h

/-- Build from a list of (value, width) pairs.  Stored as a flat branch of singletons.
    The result's `toList` equals the input list. -/
def ofList (items : List (τ × Nat)) : NDualTokens τ :=
  match items with
  | [] => empty
  | _ =>
    let n := items.length
    let children := fun (i : Fin n) =>
      NDualTree.singleton items[i.val].1 items[i.val].2
    ⟨NDualTree.ofFin n children,
     Proofs.Prelude.NDualTokens.wf_ofFin n children (fun _ => rfl)⟩

/-- `ofList` on the empty list gives `empty`. -/
@[simp] theorem ofList_nil : (ofList [] : NDualTokens τ) = empty := rfl

/-- Lift a `NTokens` tree with an explicit width function to `NDualTokens`.
    **Byte width** is fully caller-supplied via `width : τ → Nat`. -/
def ofNTokens (source : NTokens τ) (width : τ → Nat) : NDualTokens τ :=
  ofList (source.toList.map (fun v => (v, width v)))

end NDualTokens

end Silmaril
