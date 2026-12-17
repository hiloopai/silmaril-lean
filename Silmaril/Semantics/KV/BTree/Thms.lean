module

public import Silmaril.Semantics.KV.BTree.Defs
public import Silmaril.Semantics.KV.Thms
import Silmaril.Proofs.Semantics.KV.BTree

/-! # B-tree instance of the typed KV abstraction

Instantiates `KVLookup` and `KVRange` for `Silmaril.Semantics.BTree.Tree`
using the definitions from `KV.BTree.Defs` and the proofs from
`Proofs.Semantics.KV.BTree`.

## What is not provided

* **Insert and delete** are not defined on `Semantics.BTree.Tree`; physical
  B-tree mutation is in the page-operations track. The `KVMutable` instance
  will be provided when insert/delete operations and their proofs land.
* **Codec instance** connecting physical byte-level keys to logical keys:
  this depends on the physical decoder track. The `CodecKV` structure in
  `KV.Defs` is ready to receive it.
-/

public section

namespace Silmaril.Semantics.KV.BTree

open Silmaril.Semantics.BTree
open Silmaril.Semantics.KV

variable {Key Value : Type} [LinearOrder Key]

/-- `KVLookup` instance for valid B-trees. Lookup is `Tree.lookup?`, which
the existing theorem `Node.lookup_eq_entries` proves equal to `List.lookup`
on the flattened entries. -/
def kvLookup : KVLookup (ValidTree Key Value) Key Value where
  contents vt k := contents vt k
  wf _ := True  -- validity is baked into the type
  lookup vt k := vt.tree.lookup? k
  lookup_correct vt _ k := Proofs.Semantics.KV.BTree.lookup_eq_contents vt.valid k

/-- `KVRange` instance for valid B-trees. The scan filters the entry list by
the half-open interval. -/
def kvRange : KVRange (ValidTree Key Value) Key Value where
  contents vt k := contents vt k
  wf _ := True
  scan vt lower upper := entriesInRange vt.tree lower upper
  scan_ordered vt _ lower upper :=
    Proofs.Semantics.KV.BTree.entriesInRange_ordered vt.valid lower upper
  scan_sound vt _ lower upper entry hmem := by
    have hrange := Proofs.Semantics.KV.BTree.entriesInRange_inRange hmem
    exact ⟨Proofs.Semantics.KV.BTree.scan_sound_contents vt.valid hmem,
           hrange.1, hrange.2⟩
  scan_complete vt _ lower upper k v hcontents hlo hhi :=
    Proofs.Semantics.KV.BTree.scan_complete_entry vt.valid hcontents hlo hhi

/-! ## Checked examples -/

section Examples

variable {Key Value : Type} [LinearOrder Key]

/-- Lookup on the BTree KV always agrees with contents (parametric check). -/
example (vt : ValidTree Key Value) (k : Key) :
    kvLookup.lookup vt k = kvLookup.contents vt k :=
  kvLookup.lookup_correct vt trivial k

/-- Every tree is well-formed in the KV sense (validity is in the type). -/
example (vt : ValidTree Key Value) : kvLookup.wf vt := trivial

end Examples

/-- Lookup agrees with `OrderedMap.lookup?` on the ordered-map view. -/
theorem kvLookup_eq_orderedMap (vt : ValidTree Key Value) (k : Key) :
    kvLookup.lookup vt k = (vt.tree.toOrderedMap vt.valid).lookup? k :=
  Tree.lookup_eq_orderedMap vt.valid k

/-- Hit characterization: lookup returns `some v` iff `(k, v)` is in the
entries. -/
theorem kvLookup_eq_some_iff (vt : ValidTree Key Value) (k : Key) (v : Value) :
    kvLookup.lookup vt k = some v ↔ (k, v) ∈ vt.tree.entries :=
  Tree.lookup_eq_some_iff vt.valid

/-- Miss characterization: lookup returns `none` iff key `k` is not in the
entries. -/
theorem kvLookup_eq_none_iff (vt : ValidTree Key Value) (k : Key) :
    kvLookup.lookup vt k = none ↔ ∀ entry ∈ vt.tree.entries, k ≠ entry.1 :=
  Tree.lookup_eq_none_iff vt.valid

/-- The range scan returns a subset of the full entries. -/
theorem kvRange_scan_subset (vt : ValidTree Key Value) (lo hi : Option Key) :
    ∀ entry ∈ kvRange.scan vt lo hi, entry ∈ vt.tree.entries :=
  fun _entry hmem => Proofs.Semantics.KV.BTree.entriesInRange_mem hmem

/-! ## Connection to the SparseMap BTreeStore

A `BTreeStore K BK BV` (from `SparseMap.BTree`) maps storage slots to
`Tree BK BV`. Each slot contains a tree, and the `KVLookup` instance for
that tree provides lookup within a single tree. The `BTreeStore` itself
is a `SparseState` and uses `StorageSeam` for slot-level operations. The
typed KV abstraction layers compose:

1. `SparseState K (Tree BK BV)` via `StorageSeam`: slot-level read/write
2. `KVLookup (ValidTree BK BV) BK BV`: within-tree lookup

This two-level design keeps the slot-addressing concern (which tree?) separate
from the within-tree concern (which key within the tree?). -/

end Silmaril.Semantics.KV.BTree
