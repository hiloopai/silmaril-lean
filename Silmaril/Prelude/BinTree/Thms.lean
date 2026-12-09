module

public import Silmaril.Prelude.BinTree.Defs
import Silmaril.Proofs.Prelude.BinTree

/-! # Binary trees: theorems

* Fold algebra: `fold_map`, `foldRoot_eq_of_compat`, `ATree.fold_forget`.
* Shape independence: a fold gives the same value on every tree with the same leaves iff its
  combiner is associative (`shapeIndependent_iff_assoc`). Non-associative combiners (such as
  BLAKE3 parent compression) instead rely on a canonical shape: left-balanced trees are
  determined by their leaves (`eq_of_leaves_eq`).
* `balanced` is left-balanced with the given leaves; `LBTree` terms are exactly the
  left-balanced trees with `n` leaves.
-/

@[expose] public section

namespace Silmaril

universe u v w

namespace BinTree

variable {α : Type u} {β : Type v} {γ : Type w}

theorem fold_map (f : α → β) (leaf : β → γ) (node : γ → γ → γ) (tree : BinTree α) :
    (tree.map f).fold leaf node = tree.fold (leaf ∘ f) node := by
  induction tree <;> simp_all [map, fold]

theorem leaves_map (f : α → β) (tree : BinTree α) : (tree.map f).leaves = tree.leaves.map f := by
  induction tree <;> simp_all [map, leaves]

theorem leafCount_map (f : α → β) (tree : BinTree α) : (tree.map f).leafCount = tree.leafCount := by
  induction tree <;> simp_all [map, leafCount]

theorem leftBalanced_map (f : α → β) (tree : BinTree α) : (tree.map f).LeftBalanced ↔ tree.LeftBalanced := by
  induction tree <;> simp_all [map, LeftBalanced, leafCount_map]

/-- The root stage is a post-processing of the inner fold only if it commutes with it. BLAKE3 does
not have this property: its root compression sets the ROOT flag on the input. -/
theorem foldRoot_eq_of_compat {leafRoot : α → γ} {nodeRoot : β → β → γ} {leaf : α → β}
    {node : β → β → β} (post : β → γ) (onLeaf : ∀ a, leafRoot a = post (leaf a))
    (onNode : ∀ x y, nodeRoot x y = post (node x y)) (tree : BinTree α) :
    tree.foldRoot leafRoot nodeRoot leaf node = post (tree.fold leaf node) := by
  cases tree <;> simp [foldRoot, fold, onLeaf, onNode]

theorem leafCount_eq_length (tree : BinTree α) : tree.leafCount = tree.leaves.length :=
  Proofs.BinTree.leafCount_eq_length tree

theorem leafCount_pos (tree : BinTree α) : 0 < tree.leafCount := Proofs.BinTree.leafCount_pos tree

/-- With an associative combiner, the fold depends only on the leaves. -/
theorem fold_congr_of_assoc {leaf : α → β} {node : β → β → β}
    (assoc : ∀ a b c, node (node a b) c = node a (node b c))
    {lhs rhs : BinTree α} (same : lhs.leaves = rhs.leaves) : lhs.fold leaf node = rhs.fold leaf node :=
  Proofs.BinTree.fold_congr_of_assoc assoc same

/-- Associativity is also necessary for the fold to be independent of the shape. -/
theorem shapeIndependent_iff_assoc (node : α → α → α) :
    (∀ lhs rhs : BinTree α, lhs.leaves = rhs.leaves → lhs.fold id node = rhs.fold id node) ↔
      ∀ a b c, node (node a b) c = node a (node b c) :=
  Proofs.BinTree.shapeIndependent_iff_assoc node

theorem balanced_of_le_one (f : Nat → α) {n : Nat} (few : n ≤ 1) (offset : Nat) :
    balanced f n offset = .leaf (f offset) := by
  rw [balanced, dite_eq_right (by omega)]

theorem balanced_of_one_lt (f : Nat → α) {n : Nat} (many : 1 < n) (offset : Nat) :
    balanced f n offset =
      .node (balanced f (leftLeaves n) offset) (balanced f (n - leftLeaves n) (offset + leftLeaves n)) := by
  rw [balanced, dite_eq_left many]

/-- `balanced` reads only the leaves `offset, …, offset + n - 1`. -/
theorem balanced_congr {f g : Nat → α} (n : Nat) (positive : 0 < n) {offset offset' : Nat}
    (same : ∀ i < n, f (offset + i) = g (offset' + i)) : balanced f n offset = balanced g n offset' :=
  Proofs.BinTree.balanced_congr n positive same

theorem map_balanced (h : α → β) (f : Nat → α) (n offset : Nat) :
    (balanced f n offset).map h = balanced (h ∘ f) n offset := by
  induction n using Nat.strongRecOn generalizing offset with
  | _ n ih =>
    by_cases many : 1 < n
    · have := leftLeaves_lt many
      have := leftLeaves_pos n
      rw [balanced_of_one_lt f many, balanced_of_one_lt _ many, map, ih _ (by omega), ih _ (by omega)]
    · rw [balanced_of_le_one f (by omega), balanced_of_le_one _ (by omega)]; rfl

theorem leaves_balanced (f : Nat → α) (n : Nat) (positive : 0 < n) (offset : Nat) :
    (balanced f n offset).leaves = (List.range' offset n).map f :=
  Proofs.BinTree.leaves_balanced f n positive offset

theorem leafCount_balanced (f : Nat → α) (n : Nat) (positive : 0 < n) (offset : Nat) :
    (balanced f n offset).leafCount = n :=
  Proofs.BinTree.leafCount_balanced f n positive offset

theorem leftBalanced_balanced (f : Nat → α) (n : Nat) (offset : Nat) :
    (balanced f n offset).LeftBalanced :=
  Proofs.BinTree.leftBalanced_balanced f n offset

/-- A left-balanced tree is determined by its leaves. -/
theorem eq_of_leaves_eq {lhs rhs : BinTree α} (lb : lhs.LeftBalanced) (rb : rhs.LeftBalanced)
    (same : lhs.leaves = rhs.leaves) : lhs = rhs :=
  Proofs.BinTree.eq_of_leaves_eq lb rb same

/-- A left-balanced tree is the `balanced` tree of its leaves. -/
theorem eq_balanced {tree : BinTree α} (lb : tree.LeftBalanced) {f : Nat → α} {n offset : Nat}
    (positive : 0 < n) (same : tree.leaves = (List.range' offset n).map f) :
    tree = balanced f n offset :=
  eq_of_leaves_eq lb (leftBalanced_balanced f n offset) (same.trans (leaves_balanced f n positive offset).symm)

/-- Two left-balanced trees with the same number of leaves have the same shape. -/
theorem shape_eq_of_leftBalanced {lhs : BinTree α} {rhs : BinTree β} (lb : lhs.LeftBalanced)
    (rb : rhs.LeftBalanced) (count : lhs.leafCount = rhs.leafCount) :
    lhs.map (fun _ => ()) = rhs.map (fun _ => ()) := by
  apply eq_of_leaves_eq ((leftBalanced_map _ _).mpr lb) ((leftBalanced_map _ _).mpr rb)
  rw [leaves_map, leaves_map, List.map_const', List.map_const', ← leafCount_eq_length,
    ← leafCount_eq_length, count]

theorem forget_annotate {ν : Type w} (measure : α → ν) (combine : ν → ν → ν) (tree : BinTree α) :
    (tree.annotate measure combine).forget = tree :=
  Proofs.BinTree.forget_annotate measure combine tree

theorem measured_annotate {ν : Type w} (measure : α → ν) (combine : ν → ν → ν) (tree : BinTree α) :
    (tree.annotate measure combine).Measured measure combine :=
  Proofs.BinTree.measured_annotate measure combine tree

end BinTree

namespace ATree

variable {ν : Type u} {α : Type v} {β : Type v} {γ : Type w}

/-- An annotation-blind fold is a fold of the plain tree. -/
theorem fold_forget (leaf : α → γ) (node : γ → γ → γ) (tree : ATree ν α) :
    tree.fold leaf (fun _ => node) = tree.forget.fold leaf node := by
  induction tree <;> simp_all [fold, forget, BinTree.fold]

theorem forget_mapLeaves (f : α → β) (tree : ATree ν α) :
    (tree.mapLeaves f).forget = tree.forget.map f := by
  induction tree <;> simp_all [mapLeaves, forget, BinTree.map]

theorem forget_mapAnn {μ : Type u} (f : ν → μ) (tree : ATree ν α) : (tree.mapAnn f).forget = tree.forget := by
  induction tree <;> simp_all [mapAnn, forget]

theorem fold_mapLeaves (f : α → β) (leaf : β → γ) (node : ν → γ → γ → γ) (tree : ATree ν α) :
    (tree.mapLeaves f).fold leaf node = tree.fold (leaf ∘ f) node := by
  induction tree <;> simp_all [mapLeaves, fold]

end ATree

namespace LBTree

variable {α : Type u} {β : Type v}

theorem leafCount_toBinTree {n : Nat} (tree : LBTree α n) : tree.toBinTree.leafCount = n :=
  Proofs.BinTree.lb_leafCount tree

theorem length_leaves {n : Nat} (tree : LBTree α n) : tree.leaves.length = n :=
  (BinTree.leafCount_eq_length _).symm.trans (leafCount_toBinTree tree)

theorem leftBalanced_toBinTree {n : Nat} (tree : LBTree α n) : tree.toBinTree.LeftBalanced :=
  Proofs.BinTree.lb_leftBalanced tree

theorem toBinTree_ofFn (f : Nat → α) (n : Nat) (positive : 0 < n) (offset : Nat) :
    (ofFn f n positive offset).toBinTree = BinTree.balanced f n offset :=
  Proofs.BinTree.lb_toBinTree_ofFn f n positive offset

theorem toBinTree_inj {n : Nat} {lhs rhs : LBTree α n} (eq : lhs.toBinTree = rhs.toBinTree) : lhs = rhs :=
  Proofs.BinTree.lb_toBinTree_inj lhs rhs eq

/-- An `LBTree` is determined by its leaves. -/
theorem ext_leaves {n : Nat} {lhs rhs : LBTree α n} (same : lhs.leaves = rhs.leaves) : lhs = rhs :=
  toBinTree_inj (BinTree.eq_of_leaves_eq (leftBalanced_toBinTree lhs) (leftBalanced_toBinTree rhs) same)

/-- Transport along an equality of leaf counts. -/
def reindex {n m : Nat} (eq : n = m) (tree : LBTree α n) : LBTree α m := eq ▸ tree

theorem toBinTree_reindex {n m : Nat} (eq : n = m) (tree : LBTree α n) :
    (reindex eq tree).toBinTree = tree.toBinTree := by
  subst eq; rfl

/-- View a left-balanced `BinTree` as an `LBTree` with its leaf count. -/
def ofLeftBalanced : (tree : BinTree α) → tree.LeftBalanced → LBTree α tree.leafCount
  | .leaf value, _ => .leaf value
  | .node left right, ⟨count, lb, rb⟩ =>
    have := BinTree.leafCount_pos left
    have := BinTree.leafCount_pos right
    .node (n := left.leafCount + right.leafCount) (by omega) (reindex count (ofLeftBalanced left lb))
      (reindex (by omega) (ofLeftBalanced right rb))

theorem toBinTree_ofLeftBalanced (tree : BinTree α) (lb : tree.LeftBalanced) :
    (ofLeftBalanced tree lb).toBinTree = tree := by
  induction tree with
  | leaf => rfl
  | node left right lih rih =>
    obtain ⟨count, lbl, lbr⟩ := lb
    have pl := BinTree.leafCount_pos left
    show BinTree.node (reindex count (ofLeftBalanced left lbl)).toBinTree
      (reindex (m := left.leafCount + right.leafCount - BinTree.leftLeaves (left.leafCount + right.leafCount))
        (by omega) (ofLeftBalanced right lbr)).toBinTree = _
    rw [toBinTree_reindex, toBinTree_reindex, lih lbl, rih lbr]

end LBTree

end Silmaril
