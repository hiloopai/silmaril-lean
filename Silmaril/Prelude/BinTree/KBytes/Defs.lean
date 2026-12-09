module

public import Silmaril.Prelude.BinTree.Defs
public import Silmaril.Prelude.Bytes.Defs

/-! # `KBytes` page trees as annotated binary trees

A `KBytes` rope is an annotated binary tree: each node caches its byte length (the annotation)
and each leaf holds `(len, val)`, `len` bytes packed little-endian into `val`. The canonical form
`KBytes.ofChunks` is left-balanced in its chunk count, with the same split as BLAKE3
(`KBytes.leftLeaves` is `BinTree.leftLeaves`). Theorems are in
`Silmaril.Prelude.BinTree.KBytes.Thms`.
-/

@[expose] public section

namespace Silmaril.KBytes

/-- The page tree with its cached lengths as node annotations and `(len, val)` leaves. -/
def toATree : KBytes → ATree Nat (Nat × Nat)
  | .leaf len val => .leaf (len, val)
  | .node len left right => .node len left.toATree right.toATree

/-- The page tree's shape with `(len, val)` leaves. -/
def toBinTree (tree : KBytes) : BinTree (Nat × Nat) := tree.toATree.forget

end Silmaril.KBytes
