module

public import Silmaril.Prelude.BinTree.KBytes.Defs
public import Silmaril.Prelude.BinTree.Thms
import Silmaril.Proofs.Prelude.BinTree.KBytes

/-! # `KBytes` page trees as annotated binary trees: theorems

The cached lengths are the measured annotations of a well-formed tree (`measured_of_wf`), the
bytes are a fold over the leaves (`toList_eq_fold`), and the canonical form `ofChunks` is
left-balanced with one leaf per chunk literal (`leftBalanced_ofChunks`, `leafCount_ofChunks`;
the bound `2^64` is the fuel `ofChunks` uses).
-/

@[expose] public section

namespace Silmaril.KBytes

theorem leftLeaves_eq (k : Nat) : KBytes.leftLeaves k = BinTree.leftLeaves k := rfl

theorem forget_toATree (tree : KBytes) : tree.toATree.forget = tree.toBinTree := rfl

theorem toList_eq_fold (tree : KBytes) :
    tree.toList = tree.toBinTree.fold (fun leaf => unpack leaf.1 leaf.2) (· ++ ·) := by
  induction tree <;> simp_all [toList, toBinTree, toATree, ATree.forget, BinTree.fold]

theorem len_eq_fold {tree : KBytes} (wf : tree.wf = true) :
    tree.len = tree.toBinTree.fold Prod.fst (· + ·) :=
  Proofs.BinTree.KBytes.len_eq_fold wf

/-- In a well-formed tree, every cached length is the measured length of its subtree. -/
theorem measured_of_wf {tree : KBytes} (wf : tree.wf = true) : tree.toATree.Measured Prod.fst (· + ·) :=
  Proofs.BinTree.KBytes.measured_of_wf wf

/-- The canonical page tree is left-balanced. -/
theorem leftBalanced_ofChunks (c n : Nat) (chunks : List Nat) (bound : chunks.length ≤ 2 ^ 64) :
    (ofChunks c n chunks).toBinTree.LeftBalanced :=
  (Proofs.BinTree.KBytes.ofChunksAux_shape c 64 n chunks _ rfl bound).1

/-- The canonical page tree has one leaf per chunk literal (one empty leaf for no literals). -/
theorem leafCount_ofChunks (c n : Nat) (chunks : List Nat) (bound : chunks.length ≤ 2 ^ 64) :
    (ofChunks c n chunks).toBinTree.leafCount = max chunks.length 1 :=
  (Proofs.BinTree.KBytes.ofChunksAux_shape c 64 n chunks _ rfl bound).2

end Silmaril.KBytes
