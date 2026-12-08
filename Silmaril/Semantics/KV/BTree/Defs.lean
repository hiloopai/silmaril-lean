module

public import Silmaril.Semantics.KV.Defs
public import Silmaril.Semantics.BTree.Thms

/-! # B-tree KV abstraction: definitions

Defines the core types and abstraction functions for connecting B-trees to the
typed KV abstraction. The B-tree model uses `LinearOrder Key` as its comparator
(Lean/Mathlib's standard ordered type).

## Contents mapping

The logical contents of a tree are defined by `List.lookup` on the flattened
entry list (`Tree.entries`). For a valid tree this is a well-defined partial
function with unique keys (since the entries are strictly ordered).

## Range scan

The range scan filters the flattened entries by the half-open interval. On a
valid tree, the entries are already in strictly increasing key order, so the
filter preserves the ordering and is complete.
-/

@[expose] public section

namespace Silmaril.Semantics.KV.BTree

open Silmaril.Semantics.BTree
open Silmaril.Semantics.KV

variable {Key Value : Type} [LinearOrder Key]

/-- A valid B-tree as a typed KV representation. The type wraps the tree
together with its validity proof, since the KV abstraction's well-formedness
predicate needs to be decidable on the representation. -/
structure ValidTree (Key Value : Type) [LinearOrder Key] where
  tree : Tree Key Value
  valid : tree.Valid

/-- The logical contents of a tree: `List.lookup` on the flattened entries.
This is the abstraction function from tree to partial map. -/
def contents (vt : ValidTree Key Value) : Key → Option Value :=
  fun k => vt.tree.entries.lookup k

/-- The entries of a tree in a half-open interval `(lower, upper]`.
Filters the flattened entry list by the given bounds. -/
def entriesInRange (tree : Tree Key Value) (lower upper : Option Key) :
    List (Key × Value) :=
  tree.entries.filter fun entry =>
    (match lower with | none => true | some lo => decide (lo < entry.1)) &&
    (match upper with | none => true | some hi => decide (entry.1 ≤ hi))

/-- The B-tree as an `OrderedContents` instance: the flattened entry list
witnesses the contents, with ordering and membership↔contents following
from the B-tree validity invariant.

This does not assert the tree is SQLite page-backed. It characterizes
the logical ordered map of any valid B-tree, regardless of physical
origin. When `Key = (ProjectedKey × Locator)`, it models decoded
index entries with full record keys. -/
def orderedContents (_vt : ValidTree Key Value) :
    OrderedContents (ValidTree Key Value) Key Value where
  contents vt' k := contents vt' k
  wf _ := True
  orderedEntries vt' := vt'.tree.entries
  entries_ordered vt' _ := Node.entries_ordered vt'.valid
  contents_mem vt' _ k v := by
    -- contents vt' k = vt'.tree.entries.lookup k (by def)
    -- Tree.lookup_eq_some_iff: tree.lookup? k = some v ↔ (k, v) ∈ tree.entries
    -- Node.lookup_eq_entries: tree.lookup? k = tree.entries.lookup k
    rw [show contents vt' k = vt'.tree.entries.lookup k from rfl,
        show vt'.tree.entries.lookup k = vt'.tree.lookup? k
          from (Node.lookup_eq_entries vt'.valid k).symm]
    exact Tree.lookup_eq_some_iff vt'.valid

end Silmaril.Semantics.KV.BTree
