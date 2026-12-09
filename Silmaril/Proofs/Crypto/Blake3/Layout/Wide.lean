module

public import Silmaril.Proofs.Crypto.Blake3.Layout.Span
public import Silmaril.Crypto.Blake3.Wide.Thms
import Silmaril.Proofs.Crypto.Blake3.Page.Packed
import Mathlib.Tactic

/-! # Full perfect page trees are one wide batch

A tree of `2 ^ q` full pages of `2 ^ g` chunks is the perfect chunk tree of its `2 ^ (q + g)`
chunks (`tree_perfect`), which is what `Wide.tree` computes (`Wide.tree_eq`). So its chaining
value can be checked with one wide leaf stage and `q + g` wide parent levels instead of
`2 ^ (q + g)` serial chunk compressions.
-/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Layout

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.PackedPage Silmaril.Crypto.Blake3.Layout

theorem leafOutput_full (i v : Nat) : leafOutput false i 1024 v = Swar.chunkOutputNat false i 1024 v := by
  unfold leafOutput; simp only [le_refl, ite_true]; rw [Chunk1024.compress1024_eq]

theorem span_perfect (size : Nat) : ∀ (g first v off : Nat) (c : Nat → Nat),
    1024 * (first + 2 ^ g) ≤ size →
    (∀ j < 2 ^ g, c (off + j) = Swar.chunkOutputNat false (first + j) 1024 (v >>> (8192 * j))) →
    spanOutput false size g first v = Wide.perfectNat c g off
  | 0, first, v, off, c, hs, hc => by
    have := hc 0 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at this
    simp only [spanOutput, Wide.perfectNat, this]
    rw [show min 1024 (size - 1024 * first) = 1024 by simp at hs; omega, leafOutput_full]
  | g + 1, first, v, off, c, hs, hc => by
    have hp : 2 ^ (g + 1) = 2 ^ g + 2 ^ g := by rw [Nat.pow_succ]; omega
    have hns : ¬ size ≤ 1024 * (first + 2 ^ g) := by
      have := Nat.two_pow_pos g; rw [hp] at hs; omega
    simp only [spanOutput, hns, ite_false, Wide.perfectNat]
    rw [span_perfect size g first v off c (by rw [hp] at hs; omega)
        (fun j hj => hc j (by omega)),
      span_perfect size g (first + 2 ^ g) (v >>> (8192 * 2 ^ g)) (off + 2 ^ g) c
        (by rw [hp] at hs; omega) (fun j hj => by
          rw [Nat.add_assoc, hc (2 ^ g + j) (by omega), Nat.add_assoc, ← Nat.shiftRight_add,
            Nat.mul_add])]

theorem tree_perfect (g size : Nat) : ∀ {n : Nat} (t : LBTree (PackedLog (g + 10)) n) (q o off : Nat)
    (c : Nat → Nat), n = 2 ^ q → 1024 * (2 ^ g * (o + n)) ≤ size →
    (∀ i < n, ∀ j < 2 ^ g, c (off + (2 ^ g * i + j)) =
      Swar.chunkOutputNat false (2 ^ g * (o + i) + j) 1024 (t.leaves[i]!.val >>> (8192 * j))) →
    treeOutput false g size t o = Wide.perfectNat c (q + g) off
  | _, .leaf p, q, o, off, c, hn, hs, hc => by
    have hq : q = 0 := by
      rcases Nat.eq_zero_or_pos q with h | h
      · exact h
      · have := Nat.one_lt_two_pow (n := q) (by omega); omega
    subst hq
    rw [Nat.zero_add]
    exact span_perfect size g (2 ^ g * o) p.val off c (by rw [Nat.mul_add, Nat.mul_one] at hs; exact hs)
      (fun j hj => by
        have := hc 0 (by decide) j hj
        simpa [LBTree.leaves, LBTree.toBinTree, BinTree.leaves] using this)
  | n, .node many l r, q, o, off, c, hn, hs, hc => by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp at hn; omega
      · omega⟩
    have hll : BinTree.leftLeaves n = 2 ^ q' :=
      leftLeaves_eq_of (by rw [hn, Nat.pow_succ]; have := Nat.two_pow_pos q'; omega)
        (by rw [hn, Nat.pow_succ]; omega)
    have hnr : n - BinTree.leftLeaves n = 2 ^ q' := by rw [hll, hn, Nat.pow_succ]; omega
    have hgq : 2 ^ (q' + g) = 2 ^ g * 2 ^ q' := by rw [Nat.pow_add, Nat.mul_comm]
    simp only [treeOutput, show q' + 1 + g = (q' + g) + 1 by omega, Wide.perfectNat]
    rw [tree_perfect g size l q' o off c hll
        (by have : 2 ^ g * (o + BinTree.leftLeaves n) ≤ 2 ^ g * (o + n) :=
              Nat.mul_le_mul_left _ (by omega)
            omega)
        (fun i hi j hj => by rw [hc i (by omega) j hj, leaf_index_left many l r hi]),
      tree_perfect g size r q' (o + BinTree.leftLeaves n) (off + 2 ^ (q' + g)) c hnr
        (by rw [show o + BinTree.leftLeaves n + (n - BinTree.leftLeaves n) = o + n by omega]; exact hs)
        (fun i hi j hj => by
          have h := hc (BinTree.leftLeaves n + i) (by omega) j hj
          rw [leaf_index_right many l r hi] at h
          rw [show off + 2 ^ (q' + g) + (2 ^ g * i + j) =
                off + (2 ^ g * (BinTree.leftLeaves n + i) + j) by rw [hgq, hll]; ring,
            show 2 ^ g * (o + BinTree.leftLeaves n + i) + j =
                2 ^ g * (o + (BinTree.leftLeaves n + i)) + j by ring, h])]

theorem getElem!_flatMap_uniform {α β : Type} [Inhabited α] [Inhabited β] (f : α → List β) (A : Nat)
    (hf : ∀ a, (f a).length = A) (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < A) :
    (l.flatMap f)[A * i + j]! = (f l[i]!)[j]! := by
  have := getD_flatMap_uniform f A hf default l i j hi hj
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, this]

theorem length_chunkVals (g : Nat) {n : Nat} (t : LBTree (PackedLog (g + 10)) n) :
    (chunkVals g t).length = 2 ^ g * n := by
  unfold chunkVals
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, LBTree.length_leaves,
    smul_eq_mul]
  ring

theorem getElem!_chunkVals (g : Nat) {n : Nat} (t : LBTree (PackedLog (g + 10)) n) {i j : Nat}
    (hi : i < n) (hj : j < 2 ^ g) : (chunkVals g t)[2 ^ g * i + j]! = t.leaves[i]!.val >>> (8192 * j) := by
  unfold chunkVals
  rw [getElem!_flatMap_uniform _ (2 ^ g) (fun _ => by simp) _ i j (by rw [LBTree.length_leaves]; exact hi) hj]
  rw [getElem!_pos _ j (by simp; exact hj)]
  simp

/-- **A full perfect page tree is one wide batch.** -/
theorem treeOutput_wide (g size q : Nat) (t : LBTree (PackedLog (g + 10)) (2 ^ q)) (o : Nat)
    (hs : 1024 * (2 ^ g * (o + 2 ^ q)) ≤ size) :
    treeOutput false g size t o = Wide.tree false (q + g) (2 ^ g * o) (chunkVals g t) := by
  rw [Wide.tree_eq (q + g) (2 ^ g * o) (chunkVals g t)
    (by rw [length_chunkVals, Nat.pow_add, Nat.mul_comm])]
  refine tree_perfect g size t q o 0 _ rfl hs (fun i hi j hj => ?_)
  rw [Nat.zero_add, getElem!_chunkVals g t hi hj, Nat.mul_add, Nat.add_assoc]

end Silmaril.Proofs.Crypto.Blake3.Layout
