module

public import Silmaril.Prelude.BinTree.Defs
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range
import Init.Omega

public section

namespace Silmaril.Proofs.BinTree

open Silmaril

universe u v w

variable {α : Type u} {β : Type v}

theorem leafCount_eq_length (tree : BinTree α) : tree.leafCount = tree.leaves.length := by
  induction tree with
  | leaf => rfl
  | node _ _ left right => simp [BinTree.leafCount, BinTree.leaves, left, right]

theorem leafCount_pos (tree : BinTree α) : 0 < tree.leafCount := by
  induction tree with
  | leaf => exact Nat.one_pos
  | node _ _ left _ => simp only [BinTree.leafCount]; omega

theorem leaves_cons (tree : BinTree α) : ∃ first rest, tree.leaves = first :: rest := by
  induction tree with
  | leaf value => exact ⟨value, [], rfl⟩
  | node _ right left _ =>
    obtain ⟨first, rest, eq⟩ := left
    exact ⟨first, rest ++ right.leaves, by simp [BinTree.leaves, eq]⟩

/-! ## Shape independence is exactly associativity -/

section Assoc

variable {leaf : α → β} {node : β → β → β}

private theorem foldl_leaves (assoc : ∀ a b c, node (node a b) c = node a (node b c))
    (tree : BinTree α) (acc : β) :
    tree.leaves.foldl (fun acc value => node acc (leaf value)) acc = node acc (tree.fold leaf node) := by
  induction tree generalizing acc with
  | leaf => rfl
  | node _ _ left right =>
    simp only [BinTree.leaves, List.foldl_append, left, right, BinTree.fold, assoc]

private theorem fold_eq_foldl (assoc : ∀ a b c, node (node a b) c = node a (node b c))
    (tree : BinTree α) : ∀ {first rest}, tree.leaves = first :: rest →
      tree.fold leaf node = rest.foldl (fun acc value => node acc (leaf value)) (leaf first) := by
  induction tree with
  | leaf value =>
    intro first rest eq
    simp only [BinTree.leaves, List.cons.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    rfl
  | node lt rt left _ =>
    intro first rest eq
    obtain ⟨lfirst, lrest, leq⟩ := leaves_cons lt
    simp only [BinTree.leaves, leq, List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    rw [List.foldl_append, ← left leq, foldl_leaves assoc]
    rfl

theorem fold_congr_of_assoc (assoc : ∀ a b c, node (node a b) c = node a (node b c))
    {lhs rhs : BinTree α} (same : lhs.leaves = rhs.leaves) : lhs.fold leaf node = rhs.fold leaf node := by
  obtain ⟨first, rest, eq⟩ := leaves_cons lhs
  rw [fold_eq_foldl assoc lhs eq, fold_eq_foldl assoc rhs (same ▸ eq)]

end Assoc

theorem shapeIndependent_iff_assoc (node : α → α → α) :
    (∀ lhs rhs : BinTree α, lhs.leaves = rhs.leaves → lhs.fold id node = rhs.fold id node) ↔
      ∀ a b c, node (node a b) c = node a (node b c) := by
  constructor
  · intro indep a b c
    exact indep (.node (.node (.leaf a) (.leaf b)) (.leaf c)) (.node (.leaf a) (.node (.leaf b) (.leaf c))) rfl
  · intro assoc lhs rhs same
    exact fold_congr_of_assoc assoc same

/-! ## Left-balanced trees -/

theorem leaves_balanced (f : Nat → α) (n : Nat) (positive : 0 < n) (offset : Nat) :
    (BinTree.balanced f n offset).leaves = (List.range' offset n).map f := by
  induction n using Nat.strongRecOn generalizing offset with
  | _ n ih =>
    rw [BinTree.balanced]
    split
    · rename_i many
      have pos := BinTree.leftLeaves_pos n
      have lt := BinTree.leftLeaves_lt many
      simp only [BinTree.leaves]
      rw [ih _ lt pos, ih _ (by omega) (by omega), ← List.map_append, List.range'_append_1]
      congr 2; omega
    · have : n = 1 := by omega
      subst this; rfl

theorem leafCount_balanced (f : Nat → α) (n : Nat) (positive : 0 < n) (offset : Nat) :
    (BinTree.balanced f n offset).leafCount = n := by
  rw [leafCount_eq_length, leaves_balanced f n positive, List.length_map, List.length_range']

theorem leftBalanced_balanced (f : Nat → α) (n : Nat) (offset : Nat) :
    (BinTree.balanced f n offset).LeftBalanced := by
  induction n using Nat.strongRecOn generalizing offset with
  | _ n ih =>
    rw [BinTree.balanced]
    split
    · rename_i many
      have pos := BinTree.leftLeaves_pos n
      have lt := BinTree.leftLeaves_lt many
      refine ⟨?_, ih _ lt _, ih _ (by omega) _⟩
      rw [leafCount_balanced f _ pos, leafCount_balanced f _ (by omega)]
      congr 1; omega
    · trivial

theorem balanced_congr {f g : Nat → α} (n : Nat) (positive : 0 < n) {offset offset' : Nat}
    (same : ∀ i < n, f (offset + i) = g (offset' + i)) :
    BinTree.balanced f n offset = BinTree.balanced g n offset' := by
  induction n using Nat.strongRecOn generalizing offset offset' with
  | _ n ih =>
    rw [BinTree.balanced.eq_1 f n offset, BinTree.balanced.eq_1 g n offset']
    split
    · rename_i many
      have pos := BinTree.leftLeaves_pos n
      have lt := BinTree.leftLeaves_lt many
      rw [ih _ lt pos (fun i hi => same i (by omega)),
        ih _ (by omega) (by omega) (fun i hi => by
          have := same (BinTree.leftLeaves n + i) (by omega)
          rwa [← Nat.add_assoc, ← Nat.add_assoc] at this)]
    · exact congrArg BinTree.leaf (by simpa using same 0 positive)

/-- A left-balanced tree is determined by its leaves. -/
theorem eq_of_leaves_eq {lhs rhs : BinTree α} (lb : lhs.LeftBalanced) (rb : rhs.LeftBalanced)
    (same : lhs.leaves = rhs.leaves) : lhs = rhs := by
  induction lhs generalizing rhs with
  | leaf value =>
    cases rhs with
    | leaf other => simp_all [BinTree.leaves]
    | node rl rr =>
      have len := congrArg List.length same
      have := leafCount_pos rl; have := leafCount_pos rr
      simp [BinTree.leaves, ← leafCount_eq_length] at len; omega
  | node ll lr left right =>
    cases rhs with
    | leaf other =>
      have len := congrArg List.length same
      have := leafCount_pos ll; have := leafCount_pos lr
      simp [BinTree.leaves, ← leafCount_eq_length] at len; omega
    | node rl rr =>
      obtain ⟨lcount, lbl, lbr⟩ := lb
      obtain ⟨rcount, rbl, rbr⟩ := rb
      have total : ll.leafCount + lr.leafCount = rl.leafCount + rr.leafCount := by
        have := congrArg List.length same
        simpa [BinTree.leaves, ← leafCount_eq_length] using this
      have sameLeft : ll.leaves.length = rl.leaves.length := by
        rw [← leafCount_eq_length, ← leafCount_eq_length, lcount, rcount, total]
      obtain ⟨eql, eqr⟩ := List.append_inj same sameLeft
      rw [left lbl rbl eql, right lbr rbr eqr]

/-! ## Annotated trees -/

section Annotated

variable {ν : Type w} {γ : Type w}

theorem forget_annotate (measure : α → ν) (combine : ν → ν → ν) (tree : BinTree α) :
    (tree.annotate measure combine).forget = tree := by
  induction tree with
  | leaf => rfl
  | node _ _ left right => simp [BinTree.annotate, ATree.forget, left, right]

theorem measured_annotate (measure : α → ν) (combine : ν → ν → ν) (tree : BinTree α) :
    (tree.annotate measure combine).Measured measure combine := by
  induction tree with
  | leaf => trivial
  | node _ _ left right =>
    exact ⟨by simp [forget_annotate], left, right⟩

end Annotated

/-! ## Leaf-count-indexed left-balanced trees -/

theorem lb_leafCount {n : Nat} (tree : LBTree α n) : tree.toBinTree.leafCount = n := by
  induction tree with
  | leaf => rfl
  | node many _ _ left right =>
    simp only [LBTree.toBinTree, BinTree.leafCount, left, right]
    have := BinTree.leftLeaves_lt many; omega

theorem lb_leftBalanced {n : Nat} (tree : LBTree α n) : tree.toBinTree.LeftBalanced := by
  induction tree with
  | leaf => trivial
  | node many _ _ left right =>
    refine ⟨?_, left, right⟩
    simp only [lb_leafCount]
    have := BinTree.leftLeaves_lt many
    congr 1; omega

theorem lb_toBinTree_ofFn (f : Nat → α) (n : Nat) (positive : 0 < n) (offset : Nat) :
    (LBTree.ofFn f n positive offset).toBinTree = BinTree.balanced f n offset := by
  induction n using Nat.strongRecOn generalizing offset with
  | _ n ih =>
    match n, positive with
    | 1, _ => rw [LBTree.ofFn, BinTree.balanced]; rfl
    | n + 2, _ =>
      rw [LBTree.ofFn, BinTree.balanced]
      split
      · simp only [LBTree.toBinTree]
        have := BinTree.leftLeaves_lt (k := n + 2) (by omega)
        have := BinTree.leftLeaves_pos (n + 2)
        rw [ih _ (by omega), ih _ (by omega)]
      · omega

theorem lb_toBinTree_inj : ∀ {n : Nat} (lhs rhs : LBTree α n), lhs.toBinTree = rhs.toBinTree → lhs = rhs := by
  intro n lhs
  induction lhs with
  | leaf value =>
    intro rhs eq
    cases rhs with
    | leaf other => cases eq; rfl
    | node many => exact absurd many (by decide)
  | node many _ _ left right =>
    intro rhs eq
    cases rhs with
    | leaf => exact absurd many (by decide)
    | node _ rl rr =>
      simp only [LBTree.toBinTree, BinTree.node.injEq] at eq
      rw [left rl eq.1, right rr eq.2]

end Silmaril.Proofs.BinTree
