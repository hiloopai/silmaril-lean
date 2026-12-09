module

public import Silmaril.Crypto.Blake3.Fold.Defs
public import Silmaril.Prelude.BinTree.Thms
public import Silmaril.Prelude.BinTree.KBytes.Thms
import Silmaril.Crypto.Blake3.O256.Thms
import Silmaril.Crypto.Blake3.Tree.Thms
import Silmaril.Proofs.Crypto.Blake3.Fold

/-! # BLAKE3 as a fold: theorems

**Generic (any `compress : Input → CV`, any chunk width).** The chunk tree is left-balanced with
leaves `chunkAt width first bytes 0, …`; its annotated, `LBTree` and CV views agree with it; the
CV of a tree is `cvFold` of its CV leaves (`fold_cvATree`). These hold for every compression
function: nothing about BLAKE3's compression is used.

**Equivalence with the relational specification.** For every *total* compression function,
`eval?` on `geometry`/`disclose` is the fold (`eval_geometry_cv`, `eval_geometry_root`) and
`hash?` is `hashFold` (`hash_eq_hashFold`). The only conditions are those the specification
already imposes: `validSize` (fewer than `2^64` bytes / valid chunk counters). Equivalence is for
the *same* left-balanced shape: BLAKE3's parent compression is not associative, so no claim is
made for other shapes (`BinTree.shapeIndependent_iff_assoc` says exactly when a fold ignores the
shape). Instead, any left-balanced tree with the same leaves *is* the chunk tree
(`eq_chunkTree_of_leftBalanced`).

**Root stage.** The digest is the root output (`rootOutput`), not the CV fold of the whole tree:
for one chunk the last block is compressed with ROOT (flag 8) and counter 0
(`hashFold_of_le`, `hashFold_nil`); above one chunk the top parent is compressed with flags
`PARENT | ROOT = 12` instead of `4` (`hashFold_of_lt`, `parentInput_flags`). The root output
is a different function of the two subtree CVs from the internal parent CV
(`BinTree.foldRoot_eq_of_compat` states when a root stage could be a post-processing instead).
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3

open Silmaril

/-! ## Generic views -/

section Views

variable (width first : Nat) (bytes : Bytes)

theorem chunkTree_leftBalanced : (chunkTree width first bytes).LeftBalanced :=
  BinTree.leftBalanced_balanced _ _ _

theorem leaves_chunkTree :
    (chunkTree width first bytes).leaves = (List.range (chunkCount width bytes.length)).map (chunkAt width first bytes) := by
  rw [chunkTree, BinTree.leaves_balanced _ _ (by unfold chunkCount; exact Nat.succ_pos _), List.range_eq_range']

theorem leafCount_chunkTree : (chunkTree width first bytes).leafCount = chunkCount width bytes.length :=
  BinTree.leafCount_balanced _ _ (by unfold chunkCount; exact Nat.succ_pos _) _

/-- Any left-balanced tree with the chunks as leaves is the chunk tree. -/
theorem eq_chunkTree_of_leftBalanced {tree : BinTree Chunk} (lb : tree.LeftBalanced)
    (same : tree.leaves = (chunkTree width first bytes).leaves) : tree = chunkTree width first bytes :=
  BinTree.eq_of_leaves_eq lb (chunkTree_leftBalanced width first bytes) same

theorem forget_chunkATree : (chunkATree width first bytes).forget = chunkTree width first bytes :=
  BinTree.forget_annotate _ _ _

theorem measured_chunkATree :
    (chunkATree width first bytes).Measured ChunkSpan.ofChunk ChunkSpan.join :=
  BinTree.measured_annotate _ _ _

theorem toBinTree_chunkLBTree : (chunkLBTree width first bytes).toBinTree = chunkTree width first bytes :=
  LBTree.toBinTree_ofFn _ _ _ _

theorem forget_cvATree (compress : Input → CV) :
    (cvATree compress width first bytes).forget = (chunkTree width first bytes).map (chunkCV compress) := by
  rw [cvATree, ATree.forget_mapLeaves, forget_chunkATree]

/-- The annotated CV view folds (ignoring annotations) to `cvFold` of its plain CV tree, which is
the chunk-tree fold with `chunkCV` at the leaves. -/
theorem fold_cvATree (compress : Input → CV) :
    (cvATree compress width first bytes).fold id (fun _ => parentCV compress) =
      cvFold (parentCV compress) ((chunkTree width first bytes).map (chunkCV compress)) := by
  rw [ATree.fold_forget, forget_cvATree]; rfl

theorem cvFold_map (parent : O256 → O256 → O256) {α : Type} (leaf : α → O256) (tree : BinTree α) :
    cvFold parent (tree.map leaf) = tree.fold leaf parent := by
  rw [cvFold, BinTree.fold_map]; rfl

/-- The chunks concatenate back to the input. -/
theorem flatMap_leaves_chunkTree (positive : 0 < width) :
    (chunkTree width first bytes).leaves.flatMap Chunk.bytes = bytes := by
  rw [leaves_chunkTree]
  exact Proofs.Crypto.Blake3.Fold.flatMap_leaves positive first bytes

/-- The chunk tree has the shape of the canonical `KBytes` page tree with the same number of
chunks (for any leaf width `c`: both are left-balanced). -/
theorem shape_chunkTree_ofChunks (c n : Nat) (chunks : List Nat) (bound : chunks.length ≤ 2 ^ 64)
    (count : max chunks.length 1 = chunkCount width bytes.length) :
    (chunkTree width first bytes).map (fun _ => ()) = (KBytes.ofChunks c n chunks).toBinTree.map (fun _ => ()) :=
  BinTree.shape_eq_of_leftBalanced (chunkTree_leftBalanced width first bytes)
    (KBytes.leftBalanced_ofChunks c n chunks bound)
    ((leafCount_chunkTree width first bytes).trans ((KBytes.leafCount_ofChunks c n chunks bound).trans count).symm)

end Views

/-! ## Chunks: indices, full chunks and the short last chunk -/

theorem index_chunkAt (width first : Nat) (bytes : Bytes) (i : Nat) :
    (chunkAt width first bytes i).index = first + i := rfl

theorem length_chunkAt (width first : Nat) (bytes : Bytes) (i : Nat) :
    (chunkAt width first bytes i).bytes.length = min width (bytes.length - width * i) := by
  simp [chunkAt]

/-- Every chunk but the last is full. -/
theorem length_chunkAt_of_lt {width : Nat} (first : Nat) {bytes : Bytes} {i : Nat}
    (notLast : i + 1 < chunkCount width bytes.length) : (chunkAt width first bytes i).bytes.length = width := by
  rw [length_chunkAt]
  unfold chunkCount at notLast
  have : width * (i + 1) ≤ bytes.length - 1 := by
    have := Nat.mul_le_mul_left width (show i + 1 ≤ (bytes.length - 1) / width by omega)
    exact Nat.le_trans this (Nat.mul_div_le _ _)
  rw [Nat.mul_succ] at this
  omega

/-- The last chunk holds between 1 and `width` bytes of a nonempty input. -/
theorem length_last_chunkAt {width : Nat} (positive : 0 < width) (first : Nat) {bytes : Bytes}
    (nonempty : 0 < bytes.length) :
    let last := chunkAt width first bytes (chunkCount width bytes.length - 1)
    0 < last.bytes.length ∧ last.bytes.length ≤ width := by
  simp only [length_chunkAt, chunkCount, Nat.add_sub_cancel]
  have := Nat.mul_div_le (bytes.length - 1) width
  have := Nat.lt_mul_div_succ (bytes.length - 1) positive
  constructor <;> omega

theorem chunkTree_of_le {width first : Nat} {bytes : Bytes} (positive : 0 < width)
    (small : bytes.length ≤ width) : chunkTree width first bytes = .leaf ⟨first, bytes⟩ :=
  Proofs.Crypto.Blake3.Fold.chunkTree_of_le positive small

/-- Above one chunk, the tree splits at the largest power of two strictly below the chunk count. -/
theorem chunkTree_split {first : Nat} {bytes : Bytes} (large : 1024 < bytes.length) :
    chunkTree 1024 first bytes =
      .node (chunkTree 1024 first (bytes.take (1024 * BinTree.leftLeaves (chunkCount 1024 bytes.length))))
        (chunkTree 1024 (first + BinTree.leftLeaves (chunkCount 1024 bytes.length))
          (bytes.drop (1024 * BinTree.leftLeaves (chunkCount 1024 bytes.length)))) :=
  Proofs.Crypto.Blake3.Fold.chunkTree_split large

/-! ## Compression inputs: counters and flags -/

theorem parentInput_flags (root : Bool) (left right : CV) :
    (parentInput root left right).flags = if root then 12 else 4 := by
  cases root <;> rfl

theorem parentInput_counter (root : Bool) (left right : CV) : (parentInput root left right).counter = 0 := rfl

theorem chunkInput_counter (root first last : Bool) (chunk : Nat) (cv : CV) (bytes : Bytes) :
    (chunkInput root first last chunk cv bytes).counter = if root then 0 else UInt64.ofNat chunk := rfl

theorem chunkInput_flags (root first last : Bool) (chunk : Nat) (cv : CV) (bytes : Bytes) :
    (chunkInput root first last chunk cv bytes).flags =
      (if first then 1 else 0) + (if last then 2 else 0) + (if root then 8 else 0) := rfl

/-! ## Equivalence with the relational specification -/

section Compress

variable (compress : Input → CV)

/-- `geometry` with a fully disclosed opening splits the bytes into the chunk tree. -/
theorem chunks_geometry (first : Nat) (bytes : Bytes) :
    (geometry first bytes.length).chunks bytes = chunkTree 1024 first bytes :=
  Proofs.Crypto.Blake3.Fold.geometry_chunks bytes.length first bytes rfl

/-- Internal (non-root) evaluation of a subtree is the CV fold over the chunk tree. -/
theorem eval_geometry_cv (first : Nat) (bytes : Bytes) (valid : validSize (first + bytes.length)) :
    eval? (some ∘ compress) false (geometry first bytes.length) (disclose (geometry first bytes.length) bytes) =
      some (cvFold (parentCV compress) ((chunkTree 1024 first bytes).map (chunkCV compress))).toCV := by
  rw [Proofs.Crypto.Blake3.Fold.eval_cv compress _ bytes (geometry_valid first _ valid)
    (geometry_size first _).symm, chunks_geometry, cvFold_map]

/-- Root evaluation is the root stage over the chunk tree. -/
theorem eval_geometry_root (first : Nat) (bytes : Bytes) (valid : validSize (first + bytes.length)) :
    eval? (some ∘ compress) true (geometry first bytes.length) (disclose (geometry first bytes.length) bytes) =
      some (rootOutput compress (chunkTree 1024 first bytes)) := by
  rw [Proofs.Crypto.Blake3.Fold.eval_root compress _ bytes (geometry_valid first _ valid)
    (geometry_size first _).symm, chunks_geometry]

/-- The existing executable hash is the fold-based hash, for every total compression function. -/
theorem hash_eq_hashFold (bytes : Bytes) (valid : validSize bytes.length) :
    hash? (some ∘ compress) bytes = some (hashFold compress bytes) :=
  Proofs.Crypto.Blake3.Fold.hash_eq compress bytes valid

/-- `hashFold` satisfies the relational `Root` specification of its compression graph. -/
theorem root_hashFold (bytes : Bytes) (valid : validSize bytes.length) :
    Root (Compression.graph (some ∘ compress)) bytes.length (hashFold compress bytes)
      (disclose (geometry 0 bytes.length) bytes) :=
  root_graph.mp (hash_eq_hashFold compress bytes valid)

/-- The internal CV fold satisfies the relational `Trace` specification (non-root). -/
theorem trace_cvFold (first : Nat) (bytes : Bytes) (valid : validSize (first + bytes.length)) :
    Trace (Compression.graph (some ∘ compress)) false (geometry first bytes.length)
      (disclose (geometry first bytes.length) bytes)
      (cvFold (parentCV compress) ((chunkTree 1024 first bytes).map (chunkCV compress))).toCV :=
  eval_graph.mp (eval_geometry_cv compress first bytes valid)

/-! ## The root stage in each case -/

/-- A single chunk (including the empty input): the digest is the chunk's root output, whose last
block carries ROOT and counter 0. -/
theorem hashFold_of_le {bytes : Bytes} (small : bytes.length ≤ 1024) :
    hashFold compress bytes = digestBytes (chunkOutput compress true ⟨0, bytes⟩) := by
  rw [hashFold, chunkTree_of_le (by decide) small]; rfl

/-- The empty input is one empty chunk: one compression of an all-zero block with
`blockLen = 0`, counter 0 and flags `CHUNK_START | CHUNK_END | ROOT = 11`. -/
theorem hashFold_nil : hashFold compress [] = digestBytes (compress ⟨iv, paddedBlock [], 0, 0, 11⟩) := by
  rw [hashFold_of_le compress (by decide)]; rfl

/-- More than one chunk: the digest is the root parent compression (flags 12) of the CVs of the
left subtree (the largest power of two of chunks strictly below the count) and the right one. -/
theorem hashFold_of_lt {bytes : Bytes} (large : 1024 < bytes.length) :
    hashFold compress bytes =
      let split := BinTree.leftLeaves (chunkCount 1024 bytes.length)
      digestBytes (parentOutput compress true
        ((chunkTree 1024 0 (bytes.take (1024 * split))).fold (chunkCV compress) (parentCV compress)).toCV
        ((chunkTree 1024 split (bytes.drop (1024 * split))).fold (chunkCV compress) (parentCV compress)).toCV) := by
  rw [hashFold, chunkTree_split large, Nat.zero_add]; rfl

/-- The root stage equals the inner fold followed by a post-processing only under the
compatibility conditions of `BinTree.foldRoot_eq_of_compat`; for BLAKE3 the root output of a node
is `parentOutput compress true`, not a function of `parentOutput compress false`'s result. -/
theorem rootOutput_node (left right : BinTree Chunk) :
    rootOutput compress (.node left right) =
      parentOutput compress true (left.fold (chunkCV compress) (parentCV compress)).toCV
        (right.fold (chunkCV compress) (parentCV compress)).toCV := rfl

theorem rootOutput_leaf (chunk : Chunk) : rootOutput compress (.leaf chunk) = chunkOutput compress true chunk := rfl

end Compress

/-! ## The specification compression -/

/-- With the scalar compression `compress32`, the existing `hash?` is `hashFold compress32`. -/
theorem hash_compress32 (bytes : Bytes) (valid : validSize bytes.length) :
    hash? (some ∘ compress32) bytes = some (hashFold compress32 bytes) :=
  hash_eq_hashFold compress32 bytes valid

theorem root_concrete (bytes : Bytes) (valid : validSize bytes.length) :
    Root concrete bytes.length (hashFold compress32 bytes) (disclose (geometry 0 bytes.length) bytes) :=
  root_hashFold compress32 bytes valid

end Silmaril.Crypto.Blake3
