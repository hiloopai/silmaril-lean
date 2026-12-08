module

import Silmaril.Machine.SQLite.Storage.SparseMap.Thms
public import Silmaril.Semantics.BTree.Defs

/-! # Sparse-map instantiation over logical B-trees

Specializes `SparseState K V` to `V = Silmaril.Semantics.BTree.Tree BK BV`, the
layout-independent logical B-tree from `Silmaril.Semantics.BTree`. The inner key
type `BK` and value type `BV` are the B-tree's own key–value parameters; the outer
key `K` (`Nat` or `UInt64`) addresses logical storage slots.

This module provides:
* **Type aliases** (`BTreeStore`, `NatBTreeStore`, `UInt64BTreeStore`) and their
  monadic counterparts.
* **Cross-key transport** specialized to B-tree values: writing a tree at a `Nat` key
  and pulling back along `UInt64.toNat` equals pulling back first and writing at the
  `UInt64` key.
* **Checked examples** using a valid tree: a composed monadic write/read with
  `BTree.Tree.lookup?` on the result, and a UInt64 transport round-trip.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Storage.SparseMap

open Silmaril.Semantics.BTree in

/-! ## B-tree store aliases -/

section BTreeAliases

variable (K : Type) (BK BV : Type)

/-- A sparse store whose values are logical B-trees (`Semantics.BTree.Tree`).
The outer key `K` addresses storage slots; the inner `BK`/`BV` are the tree's own
key and value types. -/
abbrev BTreeStore := SparseState K (Tree BK BV)

/-- `Nat`-keyed store of logical B-trees. -/
abbrev NatBTreeStore := BTreeStore Nat BK BV

/-- `UInt64`-keyed store of logical B-trees. -/
abbrev UInt64BTreeStore := BTreeStore UInt64 BK BV

/-- State monad over a `Nat`-keyed B-tree store. -/
abbrev NatBTreeStoreM := StoreM Nat (Tree BK BV)

/-- State monad over a `UInt64`-keyed B-tree store. -/
abbrev UInt64BTreeStoreM := StoreM UInt64 (Tree BK BV)

end BTreeAliases

/-! ## Cross-key transport for B-tree values -/

section BTreeTransport

open Silmaril.Semantics.BTree in

variable {BK BV : Type}

/-- Write transport specialized to B-tree values: writing a tree at `k.toNat` in a
`Nat`-keyed store, then pulling back along `UInt64.toNat`, equals pulling back first
and writing at `k` in the `UInt64`-keyed view. -/
theorem btree_uint64_write_pullback (s : NatBTreeStore BK BV) (k : UInt64)
    (tree : Tree BK BV) :
    (s.write k.toNat tree).pullback UInt64.toNat =
      (s.pullback UInt64.toNat).write k tree :=
  uint64_write_pullback s k tree

/-- Delete transport specialized to B-tree values. -/
theorem btree_uint64_delete_pullback (s : NatBTreeStore BK BV) (k : UInt64) :
    (s.delete k.toNat).pullback UInt64.toNat =
      (s.pullback UInt64.toNat).delete k :=
  uint64_delete_pullback s k

end BTreeTransport

/-! ## Checked examples with valid trees -/

section BTreeExamples

open Silmaril.Semantics.BTree

/-- A single-entry leaf tree: legal by construction. -/
private def singleLeaf : Tree Nat String := ⟨0, [(5, "five")]⟩

/-- Validity of `singleLeaf`: singleton leaves are trivially ordered and in range. -/
private theorem singleLeaf_valid : singleLeaf.Valid := by
  simp [singleLeaf, Tree.Valid, Node.ValidWithin, InRange]

/-- **Composed monadic write/read on a valid tree**: write `singleLeaf` at slot 1,
read it back, and look up key 5 inside the returned tree. The composed result is
`some "five"` and the state retains the write. -/
example :
    (do let () ← writeM 1 singleLeaf
        let tree? ← readM 1
        pure (tree?.bind (Tree.lookup? · 5))
     : NatBTreeStoreM Nat String (Option String))
      SparseState.empty =
    (some "five", SparseState.empty.write 1 singleLeaf) := by
  simp [writeM, readM, bind, StateT.bind, pure, StateT.pure,
        SparseState.empty, SparseState.write,
        singleLeaf, Tree.lookup?, Node.lookup?]

/-- **UInt64 B-tree transport round-trip**: write a valid tree at `Nat` key 1, pull back
along `UInt64.toNat`, and read at `(1 : UInt64)`. The tree is preserved. -/
example :
    ((SparseState.empty : NatBTreeStore Nat String).write 1 singleLeaf).pullback
      UInt64.toNat (1 : UInt64) =
    some singleLeaf := by
  simp [SparseState.pullback, SparseState.write, SparseState.empty, singleLeaf]

end BTreeExamples

end Silmaril.Machine.SQLite.Storage.SparseMap
