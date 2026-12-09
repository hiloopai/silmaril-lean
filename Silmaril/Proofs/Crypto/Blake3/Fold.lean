module

public import Silmaril.Crypto.Blake3.Fold.Defs
import Silmaril.Crypto.Blake3.O256.Thms
import Silmaril.Crypto.Blake3.Tree.Thms
import Silmaril.Prelude.BinTree.Thms
import Init.Data.List.TakeDrop
import Init.Omega

public section

namespace Silmaril.Proofs.Crypto.Blake3.Fold

open Silmaril Silmaril.Crypto.Blake3

universe u
variable {α : Type u}

/-! ## Chunk arithmetic -/

theorem chunkCount_le {width size : Nat} (positive : 0 < width) (small : size ≤ width) :
    chunkCount width size = 1 := by
  simp only [chunkCount, Nat.add_eq_right]
  exact Nat.div_eq_of_lt (by omega)

theorem splitBytes_eq {size : Nat} :
    splitBytes size = 1024 * BinTree.leftLeaves (chunkCount 1024 size) := by
  simp [splitBytes, BinTree.leftLeaves, chunkCount]

theorem chunkAt_zero_of_le {width first : Nat} {bytes : Bytes} (small : bytes.length ≤ width) :
    chunkAt width first bytes 0 = ⟨first, bytes⟩ := by
  simp [chunkAt, List.take_of_length_le small]

theorem chunkTree_of_le {width first : Nat} {bytes : Bytes} (positive : 0 < width)
    (small : bytes.length ≤ width) : chunkTree width first bytes = .leaf ⟨first, bytes⟩ := by
  rw [chunkTree, chunkCount_le positive small, BinTree.balanced_of_le_one _ (Nat.le_refl 1)]
  exact congrArg BinTree.leaf (chunkAt_zero_of_le small)

private theorem flatten_chunks (width : Nat) : ∀ (k : Nat) (bytes : Bytes), bytes.length ≤ width * k →
    ((List.range k).map fun i => (bytes.drop (width * i)).take width).flatten = bytes
  | 0, bytes, bound => by simp at bound; simp [bound]
  | k + 1, bytes, bound => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have rest := flatten_chunks width k (bytes.drop width) (by simp; rw [Nat.mul_succ] at bound; omega)
    have : (fun i => (bytes.drop (width * i)).take width) ∘ Nat.succ =
        fun i => ((bytes.drop width).drop (width * i)).take width := by
      funext i; simp [Nat.mul_succ, Nat.add_comm]
    rw [this, rest]
    simp

theorem flatMap_leaves {width : Nat} (positive : 0 < width) (first : Nat) (bytes : Bytes) :
    ((List.range (chunkCount width bytes.length)).map (chunkAt width first bytes)).flatMap Chunk.bytes = bytes := by
  rw [List.flatMap_def, List.map_map]
  apply flatten_chunks
  unfold chunkCount
  have := Nat.lt_mul_div_succ (bytes.length - 1) positive
  omega

/-! ## `geometry` + `disclose` is the left-balanced chunk tree -/

theorem geometry_chunks (size : Nat) : ∀ (first : Nat) (bytes : Bytes), bytes.length = size →
    (geometry first size).chunks bytes = chunkTree 1024 first bytes := by
  induction size using Nat.strongRecOn with
  | _ size ih =>
    intro first bytes len
    by_cases small : size ≤ 1024
    · rw [geometry, dite_eq_left small, chunkTree_of_le (by decide) (by omega)]
      rfl
    · rw [geometry, dite_eq_right small]
      simp only [Shape.chunks, geometry_size]
      have many : 1 < chunkCount 1024 size := by unfold chunkCount; omega
      have pos := BinTree.leftLeaves_pos (chunkCount 1024 size)
      have lt := BinTree.leftLeaves_lt many
      rw [splitBytes_eq, chunkTree, len, BinTree.balanced_of_one_lt _ many]
      generalize BinTree.leftLeaves (chunkCount 1024 size) = p at pos lt ⊢
      unfold chunkCount at lt ⊢
      rw [ih (1024 * p) (by omega) first _ (by simp; omega),
        ih (size - 1024 * p) (by omega) _ _ (by simp; omega)]
      unfold chunkTree
      rw [show chunkCount 1024 (bytes.take (1024 * p)).length = p by simp [chunkCount]; omega,
        show chunkCount 1024 (bytes.drop (1024 * p)).length = (size - 1) / 1024 + 1 - p by
          simp [chunkCount]; omega]
      congr 1
      · apply BinTree.balanced_congr _ pos
        intro i hi
        simp only [chunkAt, Nat.zero_add, List.drop_take, List.take_take, Chunk.mk.injEq, true_and]
        congr 1
        omega
      · apply BinTree.balanced_congr _ (by omega)
        intro i hi
        simp only [chunkAt, Nat.zero_add, List.drop_drop, Chunk.mk.injEq]
        constructor
        · rw [Nat.mul_div_cancel_left _ (by decide)]; omega
        · congr 2; rw [Nat.mul_add]

/-- Above one chunk, the chunk tree splits at `leftLeaves` chunks, as `geometry` does. -/
theorem chunkTree_split {first : Nat} {bytes : Bytes} (large : 1024 < bytes.length) :
    chunkTree 1024 first bytes =
      .node (chunkTree 1024 first (bytes.take (1024 * BinTree.leftLeaves (chunkCount 1024 bytes.length))))
        (chunkTree 1024 (first + BinTree.leftLeaves (chunkCount 1024 bytes.length))
          (bytes.drop (1024 * BinTree.leftLeaves (chunkCount 1024 bytes.length)))) := by
  have many : 1 < chunkCount 1024 bytes.length := by unfold chunkCount; omega
  have lt := BinTree.leftLeaves_lt many
  have pos := BinTree.leftLeaves_pos (chunkCount 1024 bytes.length)
  rw [← geometry_chunks bytes.length first bytes rfl, geometry, dite_eq_right (by omega)]
  simp only [Shape.chunks, geometry_size, splitBytes_eq]
  generalize BinTree.leftLeaves (chunkCount 1024 bytes.length) = p at lt pos ⊢
  unfold chunkCount at lt
  rw [geometry_chunks _ first _ (by simp; omega), geometry_chunks _ _ _ (by simp),
    Nat.mul_div_cancel_left _ (by decide)]

/-! ## Evaluation with a total compression function -/

section Compress

variable (compress : Input → CV)

theorem chain_some (root : Bool) (chunk : Nat) : ∀ (more : Nat) (first : Bool) (cv : CV) (bytes : Bytes),
    more = (bytes.length - 1) / 64 →
      chain? (some ∘ compress) root chunk more first cv bytes =
        some (chunkChain compress root chunk more first cv bytes)
  | 0, first, cv, bytes, eq => by
    have : bytes.length ≤ 64 := by omega
    simp [chain?, chunkChain, this]
  | more + 1, first, cv, bytes, eq => by
    have large : 64 < bytes.length := by omega
    simp only [chain?, chunkChain, large, ite_true, Function.comp]
    exact chain_some root chunk more false _ _ (by simp; omega)

theorem eval_cv : ∀ (shape : Shape) (bytes : Bytes), shape.Valid → bytes.length = shape.size →
    eval? (some ∘ compress) false shape (disclose shape bytes) =
      some ((shape.chunks bytes).fold (chunkCV compress) (parentCV compress)).toCV
  | .leaf chunk size, bytes, ⟨small, valid⟩, len => by
    simp only [Shape.size] at len
    have ok : leafOK chunk size bytes := ⟨len, small, valid⟩
    simp only [disclose, eval?, ok, ite_true, Shape.chunks, BinTree.fold, chunkCV, O256.toCV_toO256,
      chunkOutput]
    rw [chain_some compress false chunk _ true iv bytes (by rw [len])]
    rw [len]
  | .fork left right, bytes, ⟨lv, rv⟩, len => by
    have llen : (bytes.take left.size).length = left.size := by
      simp [Shape.size] at len; simp; omega
    have rlen : (bytes.drop left.size).length = right.size := by
      simp [Shape.size] at len; simp; omega
    simp [disclose, eval?, eval_cv left _ lv llen, eval_cv right _ rv rlen, Shape.chunks, BinTree.fold,
      parentCV, parentOutput]

theorem eval_root (shape : Shape) (bytes : Bytes) (valid : shape.Valid) (len : bytes.length = shape.size) :
    eval? (some ∘ compress) true shape (disclose shape bytes) = some (rootOutput compress (shape.chunks bytes)) := by
  cases shape with
  | leaf chunk size =>
    obtain ⟨small, validChunk⟩ := valid
    simp only [Shape.size] at len
    have ok : leafOK chunk size bytes := ⟨len, small, validChunk⟩
    simp only [disclose, eval?, ok, ite_true, Shape.chunks, rootOutput, BinTree.foldRoot, chunkOutput]
    rw [chain_some compress true chunk _ true iv bytes (by rw [len])]
    rw [len]
  | fork left right =>
    obtain ⟨lv, rv⟩ := valid
    have llen : (bytes.take left.size).length = left.size := by
      simp [Shape.size] at len; simp; omega
    have rlen : (bytes.drop left.size).length = right.size := by
      simp [Shape.size] at len; simp; omega
    simp [disclose, eval?, eval_cv compress left _ lv llen, eval_cv compress right _ rv rlen,
      Shape.chunks, rootOutput, BinTree.foldRoot, parentOutput]

theorem hash_eq (bytes : Bytes) (valid : validSize bytes.length) :
    hash? (some ∘ compress) bytes = some (hashFold compress bytes) := by
  have shapeValid := geometry_valid 0 bytes.length (by simpa using valid)
  simp only [hash?, root?, valid, ite_true,
    eval_root compress _ bytes shapeValid (geometry_size 0 bytes.length).symm,
    geometry_chunks bytes.length 0 bytes rfl, Option.map_some, hashFold]

end Compress

end Silmaril.Proofs.Crypto.Blake3.Fold
