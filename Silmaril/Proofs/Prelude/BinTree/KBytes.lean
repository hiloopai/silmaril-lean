module

public import Silmaril.Prelude.BinTree.KBytes.Defs
import Silmaril.Prelude.BinTree.Thms
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas
import Init.Omega

public section

namespace Silmaril.Proofs.BinTree.KBytes

open Silmaril

theorem len_eq_fold {tree : KBytes} (wf : tree.wf = true) :
    tree.len = tree.toBinTree.fold Prod.fst (· + ·) := by
  induction tree with
  | leaf => rfl
  | node len left right lih rih =>
    simp only [KBytes.wf, Bool.and_eq_true, beq_iff_eq] at wf
    obtain ⟨⟨eq, lwf⟩, rwf⟩ := wf
    simp only [KBytes.len, KBytes.toBinTree, KBytes.toATree, ATree.forget, BinTree.fold] at *
    rw [eq, lih lwf, rih rwf]

theorem measured_of_wf {tree : KBytes} (wf : tree.wf = true) :
    tree.toATree.Measured Prod.fst (· + ·) := by
  induction tree with
  | leaf => trivial
  | node len left right lih rih =>
    simp only [KBytes.wf, Bool.and_eq_true, beq_iff_eq] at wf
    obtain ⟨⟨eq, lwf⟩, rwf⟩ := wf
    refine ⟨?_, lih lwf, rih rwf⟩
    rw [eq, len_eq_fold lwf, len_eq_fold rwf]
    rfl

private theorem chain_shape (c n : Nat) (chunks : List Nat) (few : chunks.length ≤ 1) :
    (KBytes.chain c n chunks).toBinTree.LeftBalanced ∧ (KBytes.chain c n chunks).toBinTree.leafCount = 1 := by
  match chunks, few with
  | [], _ => exact ⟨trivial, rfl⟩
  | [_], _ => exact ⟨trivial, rfl⟩

private theorem left_bound {k fuel : Nat} (many : 1 < k) (bound : k ≤ 2 ^ (fuel + 1)) :
    BinTree.leftLeaves k ≤ 2 ^ fuel ∧ k - BinTree.leftLeaves k ≤ 2 ^ fuel := by
  have lt : Nat.log2 (k - 1) < fuel + 1 := (Nat.log2_lt (by omega)).mpr (by omega)
  have pow : BinTree.leftLeaves k ≤ 2 ^ fuel := Nat.pow_le_pow_right (by decide) (by omega)
  have self := Nat.lt_log2_self (n := k - 1)
  rw [Nat.pow_succ] at self
  refine ⟨pow, ?_⟩
  unfold BinTree.leftLeaves
  omega

theorem ofChunksAux_shape (c : Nat) : ∀ (fuel n : Nat) (chunks : List Nat) (k : Nat),
    chunks.length = k → k ≤ 2 ^ fuel →
      (KBytes.ofChunksAux c fuel n chunks k).toBinTree.LeftBalanced ∧
        (KBytes.ofChunksAux c fuel n chunks k).toBinTree.leafCount = max k 1
  | 0, n, chunks, k, len, bound => by
    rw [KBytes.ofChunksAux]
    obtain ⟨lb, count⟩ := chain_shape c n chunks (by simp at bound; omega)
    exact ⟨lb, by rw [count]; omega⟩
  | fuel + 1, n, chunks, k, len, bound => by
    rw [KBytes.ofChunksAux]
    split
    · obtain ⟨lb, count⟩ := chain_shape c n chunks (by omega)
      exact ⟨lb, by rw [count]; omega⟩
    · rename_i many
      have hp : KBytes.leftLeaves k = BinTree.leftLeaves k := rfl
      simp only [hp]
      have pos := BinTree.leftLeaves_pos k
      have lt := BinTree.leftLeaves_lt (k := k) (by omega)
      obtain ⟨lbound, rbound⟩ := left_bound (k := k) (fuel := fuel) (by omega) bound
      obtain ⟨llb, lcount⟩ := ofChunksAux_shape c fuel (min n (BinTree.leftLeaves k * c))
        (chunks.take (BinTree.leftLeaves k)) _ (by simp; omega) lbound
      obtain ⟨rlb, rcount⟩ := ofChunksAux_shape c fuel (n - BinTree.leftLeaves k * c)
        (chunks.drop (BinTree.leftLeaves k)) (k - BinTree.leftLeaves k) (by simp [len]) rbound
      simp only [KBytes.toBinTree, KBytes.toATree, ATree.forget, BinTree.leafCount] at llb rlb lcount rcount ⊢
      refine ⟨⟨?_, llb, rlb⟩, ?_⟩
      · rw [lcount, rcount, show max (BinTree.leftLeaves k) 1 = BinTree.leftLeaves k by omega,
          show max (k - BinTree.leftLeaves k) 1 = k - BinTree.leftLeaves k by omega,
          show BinTree.leftLeaves k + (k - BinTree.leftLeaves k) = k by omega]
      · rw [lcount, rcount]; omega

end Silmaril.Proofs.BinTree.KBytes
