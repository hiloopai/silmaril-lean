module

public import Silmaril.Crypto.Blake3.Page.Packed.Defs
public import Silmaril.Crypto.Blake3.Page.Swar.Thms
public import Silmaril.Crypto.Blake3.Chunk1024.Thms
import Silmaril.Proofs.Crypto.Blake3.Swar.Compress
import Mathlib.Tactic

/-! # The one-number-per-chunk hash is the existing paged hash

`balanced_fold`: the existing chunk tree (`BinTree.balanced` over `PagedInput.chunkAt`) folds to
the same chaining value as `PackedPage.treeCV` on the `LBTree` of leaves, for every subtree;
`blake3HashPacked_eq` assembles the root stage, the empty input and the page list.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Page.Packed

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.PackedPage

/-- The chunk at index `i` of a page list, as `PagedInput.chunkAt` builds it (first chunk `0`). -/
def chunkFn (L : List Blake3Page) (size : Nat) (i : Nat) : PageChunk :=
  ⟨0 + i, L.getD i Blake3Page.zero, min 1024 (size - 1024 * i)⟩

theorem toNat_ofPacked (c : Packed8192) : (Blake3Page.ofPacked c).toNat = c.val := by
  rw [Blake3Page.ofPacked_eq, Blake3Page.toNat_ofNatWrap, Nat.mod_eq_of_lt c.isLt]

theorem outputNat_chunk (root : Bool) (i len : Nat) (c : Packed8192) :
    (PageChunk.mk i (Blake3Page.ofPacked c) len).outputNat root = leafOutput root i len c.val := by
  unfold PageChunk.outputNat leafOutput
  split_ifs
  · rw [Swar.pageOutputNat_eq_chunkOutputNat, toNat_ofPacked, Chunk1024.compress1024_eq]
  · rw [toNat_ofPacked]

theorem chunkOutputNat_lt (root : Bool) (i len v : Nat) : Swar.chunkOutputNat root i len v < 2 ^ 256 := by
  rw [Swar.chunkOutputNat_unpack]; exact (CV.toO256 _).isLt

theorem leafOutput_lt (root : Bool) (i len v : Nat) : leafOutput root i len v < 2 ^ 256 := by
  unfold leafOutput; split_ifs
  · rw [Chunk1024.compress1024_eq]; exact chunkOutputNat_lt _ _ _ _
  · exact chunkOutputNat_lt _ _ _ _

theorem parentNat_ofNat (root : Bool) {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    Swar.parentNat root (BitVec.ofNat 256 a).toNat (BitVec.ofNat 256 b).toNat = Swar.parentNat root a b ∧
      Swar.parentNat root a b < 2 ^ 256 := by
  have e1 : (BitVec.ofNat 256 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have e2 : (BitVec.ofNat 256 b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  refine ⟨by rw [e1, e2], ?_⟩
  have := Swar.parentNat_eq root (BitVec.ofNat 256 a) (BitVec.ofNat 256 b)
  rw [e1, e2] at this; rw [this]; exact (CV.toO256 _).isLt

theorem getElem!_append_left' {α : Type} [Inhabited α] (l r : List α) {j : Nat} (h : j < l.length) :
    (l ++ r)[j]! = l[j]! := by
  rw [getElem!_pos (l ++ r) j (by simp; omega), getElem!_pos l j h, List.getElem_append_left]

theorem getElem!_append_right' {α : Type} [Inhabited α] (l r : List α) {j : Nat} (h : j < r.length) :
    (l ++ r)[l.length + j]! = r[j]! := by
  rw [getElem!_pos (l ++ r) _ (by simp; omega), getElem!_pos r j h, List.getElem_append_right (by omega)]
  simp

theorem length_toList {α : Type} : ∀ {n : Nat} (pt : PageTree α n), pt.toList.length = n
  | _, .empty => rfl
  | _, .tree t => LBTree.length_leaves t

theorem leaves_node {n : Nat} (many : 1 < n) (l : LBTree Packed8192 (BinTree.leftLeaves n))
    (r : LBTree Packed8192 (n - BinTree.leftLeaves n)) :
    (LBTree.node many l r).leaves = l.leaves ++ r.leaves := rfl

/-- **Every subtree.** The existing fold of a subtree is `treeCV` on its `LBTree`. -/
theorem balanced_fold (L : List Blake3Page) (size : Nat) : ∀ {n : Nat} (t : LBTree Packed8192 n) (o : Nat),
    (∀ j < n, L.getD (o + j) Blake3Page.zero = Blake3Page.ofPacked t.leaves[j]!) →
    (BinTree.balanced (chunkFn L size) n o).fold PageChunk.cvSwar Swar.parentCVSwar =
        BitVec.ofNat 256 (treeCV size t o) ∧ treeCV size t o < 2 ^ 256
  | _, .leaf c, o, h => by
    rw [BinTree.balanced_of_le_one _ (le_refl 1)]
    have hc := h 0 (by decide)
    simp only [Nat.add_zero] at hc
    refine ⟨?_, leafOutput_lt _ _ _ _⟩
    show BitVec.ofNat 256 ((chunkFn L size o).outputNat false) = _
    rw [chunkFn, hc, Nat.zero_add, show (LBTree.leaf c).leaves[0]! = c from rfl, outputNat_chunk]
    rfl
  | n, .node many l r, o, h => by
    have hlen := LBTree.length_leaves l
    have hl := balanced_fold L size l o (fun j hj => by
      rw [h j (by have := BinTree.leftLeaves_lt many; omega), leaves_node,
        getElem!_append_left' _ _ (by omega)])
    have hr := balanced_fold L size r (o + BinTree.leftLeaves n) (fun j hj => by
      have hr := LBTree.length_leaves r
      have e : (l.leaves ++ r.leaves)[BinTree.leftLeaves n + j]! = r.leaves[j]! := by
        have := getElem!_append_right' l.leaves r.leaves (j := j) (by omega)
        rwa [hlen] at this
      rw [Nat.add_assoc, h (BinTree.leftLeaves n + j) (by omega), leaves_node, e])
    rw [BinTree.balanced_of_one_lt _ many]
    simp only [BinTree.fold]
    rw [hl.1, hr.1]
    have p := parentNat_ofNat false hl.2 hr.2
    refine ⟨?_, p.2⟩
    show BitVec.ofNat 256 (Swar.parentNat false _ _) = _
    rw [p.1]; rfl

/-- **The root stage.** -/
theorem balanced_root (L : List Blake3Page) (size : Nat) {n : Nat} (t : LBTree Packed8192 n)
    (h : ∀ j < n, L.getD (0 + j) Blake3Page.zero = Blake3Page.ofPacked t.leaves[j]!) :
    pageTreeRootSwar (BinTree.balanced (chunkFn L size) n 0) = BitVec.ofNat 256 (treeRoot size t) := by
  cases t with
  | leaf c =>
    rw [BinTree.balanced_of_le_one _ (le_refl 1)]
    have hc := h 0 (by decide)
    show BitVec.ofNat 256 ((chunkFn L size 0).outputNat true) = _
    rw [chunkFn, hc, show (LBTree.leaf c).leaves[0]! = c from rfl, outputNat_chunk]
    rfl
  | node many l r =>
    have hl := balanced_fold L size l 0 (fun j hj => by
      rw [h j (by have := BinTree.leftLeaves_lt many; omega), leaves_node,
        getElem!_append_left' _ _ (by have := LBTree.length_leaves l; omega)])
    have hr := balanced_fold L size r (0 + BinTree.leftLeaves n) (fun j hj => by
      have hlen := LBTree.length_leaves l
      have hr := LBTree.length_leaves r
      have e : (l.leaves ++ r.leaves)[BinTree.leftLeaves n + j]! = r.leaves[j]! := by
        have := getElem!_append_right' l.leaves r.leaves (j := j) (by omega)
        rwa [hlen] at this
      rw [Nat.add_assoc, h (BinTree.leftLeaves n + j) (by omega), leaves_node, e])
    rw [BinTree.balanced_of_one_lt _ many]
    unfold pageTreeRootSwar
    simp only [BinTree.foldRoot]
    rw [hl.1, hr.1, (parentNat_ofNat true hl.2 hr.2).1, Nat.zero_add]
    rfl

theorem pages_root (size : Nat) : ∀ {n : Nat} (pt : PageTree Packed8192 n), n = pageCount 1024 size →
    pageTreeRootSwar (BinTree.balanced (chunkFn (pt.toList.map Blake3Page.ofPacked) size)
      (_root_.Silmaril.Crypto.Blake3.chunkCount 1024 size) 0) = BitVec.ofNat 256 (pagesRoot size pt)
  | _, .empty, hn => by
    have hs : size = 0 := by unfold pageCount at hn; omega
    subst hs
    rw [show _root_.Silmaril.Crypto.Blake3.chunkCount 1024 0 = 1 from rfl, BinTree.balanced_of_le_one _ (le_refl 1)]
    show BitVec.ofNat 256 ((chunkFn [] 0 0).outputNat true) = _
    rfl
  | n, .tree t, hn => by
    have hpos := LBTree.length_leaves t
    have hn1 : 0 < n := by
      cases t with
      | leaf _ => decide
      | node many _ _ => omega
    have hc : _root_.Silmaril.Crypto.Blake3.chunkCount 1024 size = n := by unfold _root_.Silmaril.Crypto.Blake3.chunkCount; unfold pageCount at hn; omega
    rw [hc]
    exact balanced_root _ size t (fun j hj => by
      simp only [PageTree.toList, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by rw [hpos]; exact hj), Option.map_some, Option.getD_some,
        getElem!_pos t.leaves j (by rw [hpos]; exact hj)])

theorem byte_of_word (x k : Nat) (hk : k < 4) : x % 2 ^ 32 / 256 ^ k % 256 = x / 256 ^ k % 256 := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · simp [hj, show j + 8 * k < 32 by omega]
  · simp [hj]

theorem digestBytes_eq_unpack {r : Nat} (hr : r < 2 ^ 256) :
    digestBytes (O256.toCV (BitVec.ofNat 256 r)) = KBytes.unpack 32 r := by
  have ho : (BitVec.ofNat 256 r).toNat = r := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  apply List.ext_getElem (by simp [digestBytes, KBytes.length_unpack])
  intro i h1 h2
  rw [Base256.getElem_unpack]
  simp only [digestBytes, Vector.getElem_toList, Vector.getElem_ofFn, O256.toCV]
  have hw : (O256.word (BitVec.ofNat 256 r) (i / 4)).toNat = r / 2 ^ (32 * (i / 4)) % 2 ^ 32 := by
    rw [← Silmaril.Proofs.Crypto.Blake3.Swar.word_toNat, ho]
    simp [Silmaril.Crypto.Blake3.Swar.word, Nat.shiftRight_eq_div_pow]
    rfl
  have key : ∀ k, k < 4 → i % 4 = k →
      wordByte (O256.word (BitVec.ofNat 256 r) (i / 4)) k = Base256.digit r i := by
    intro k hk hik
    apply UInt8.toNat.inj
    have e : (wordByte (O256.word (BitVec.ofNat 256 r) (i / 4)) k).toNat =
        (O256.word (BitVec.ofNat 256 r) (i / 4)).toNat / 256 ^ k % 256 := by
      interval_cases k <;>
        simp [wordByte, Silmaril.Crypto.Word.unpack32LE, Silmaril.Crypto.toBytesLE32, UInt8.toNat_ofNat']
    rw [e, hw, byte_of_word _ _ hk, Nat.div_div_eq_div_mul, Base256.digit, UInt8.toNat_ofNat',
      show (2 : Nat) ^ (32 * (i / 4)) * 256 ^ k = 256 ^ i by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega]
  exact key (i % 4) (Nat.mod_lt _ (by decide)) rfl

theorem treeCV_lt (size : Nat) : ∀ {n : Nat} (t : LBTree Packed8192 n) (o : Nat), treeCV size t o < 2 ^ 256
  | _, .leaf _, _ => leafOutput_lt _ _ _ _
  | _, .node _ l r, o => (parentNat_ofNat false (treeCV_lt size l o) (treeCV_lt size r _)).2

theorem treeRoot_lt (size : Nat) : ∀ {n : Nat} (t : LBTree Packed8192 n), treeRoot size t < 2 ^ 256
  | _, .leaf _ => leafOutput_lt _ _ _ _
  | _, .node _ l r => (parentNat_ofNat true (treeCV_lt size l 0) (treeCV_lt size r _)).2

theorem pagesRoot_lt (size : Nat) : ∀ {n : Nat} (pt : PageTree Packed8192 n), pagesRoot size pt < 2 ^ 256
  | _, .empty => chunkOutputNat_lt _ _ _ _
  | _, .tree t => treeRoot_lt size t

/-- **The direct hash is the existing paged hash.** -/
theorem blake3HashPacked_eq (x : PagedBytes Packed8192) : x.blake3HashPacked = x.blake3HashSwar := by
  have hchunks : x.blake3Chunks = x.pages.toList.map Blake3Page.ofPacked := by
    simp only [PagedBytes.blake3Chunks, PagedBytes.pageList]
    induction x.pages.toList with
    | nil => rfl
    | cons p ps ih => rw [List.flatMap_cons, ih]; rfl
  have hlen : (x.pages.toList.map Blake3Page.ofPacked).length = pageCount 1024 x.size := by
    rw [List.length_map, length_toList]
  unfold PagedBytes.blake3HashPacked PagedBytes.blake3HashSwar PagedInput.hashSwar
  rw [← digestBytes_eq_unpack (pagesRoot_lt _ _)]
  congr 2
  show BitVec.ofNat 256 (pagesRoot x.size x.pages) = pageTreeRootSwar (BinTree.balanced _ _)
  rw [← pages_root x.size x.pages rfl]
  congr 2
  · funext i
    simp only [chunkFn, PagedInput.chunkAt, PagedBytes.blake3Input, hchunks,
      List.take_of_length_le (le_of_eq hlen)]

/-! ## Short tails: exactly the logical bytes are hashed -/

theorem leafOutput_spec (root : Bool) (index : Nat) {len : Nat} (h : len ≤ 1024) (v : Nat) :
    leafOutput root index len v =
      (CV.toO256 (chunkOutput compress32 root ⟨index, KBytes.unpack len v⟩)).toNat := by
  unfold leafOutput
  split
  · obtain rfl : len = 1024 := by omega
    exact Chunk1024.compress1024_unpack root index v
  · exact Swar.chunkOutputNat_unpack root index len v

theorem unpack_mod_of_le {k n : Nat} (h : k ≤ n) (v : Nat) :
    KBytes.unpack k (v % 256 ^ n) = KBytes.unpack k v := by
  rw [← Base256.unpack_mod_pow k (v % 256 ^ n),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 h), Base256.unpack_mod_pow]

theorem unpack_add_mul (k a b : Nat) : KBytes.unpack k (a + 256 ^ k * b) = KBytes.unpack k a := by
  rw [← Base256.unpack_mod_pow k (a + _), Nat.add_mul_mod_self_left, Base256.unpack_mod_pow]

theorem leVal_replicate_zero : ∀ n : Nat, KBytes.leVal (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, ← List.singleton_append, KBytes.leVal_append, leVal_replicate_zero n]
    rfl

theorem leafOutput_padded (root : Bool) (index : Nat) (bs : List UInt8) (h : bs.length ≤ 1024)
    (pad : Nat) :
    leafOutput root index bs.length (KBytes.leVal (bs ++ List.replicate pad 0) % 2 ^ 8192) =
      (CV.toO256 (chunkOutput compress32 root ⟨index, bs⟩)).toNat := by
  rw [leafOutput_spec root index h, show (2 : Nat) ^ 8192 = 256 ^ 1024 by norm_num,
    unpack_mod_of_le h, KBytes.leVal_append, unpack_add_mul, KBytes.unpack_leVal]

theorem toSectors_snd_eq_zero {c : Packed8192} (h : c.val < 2 ^ 4096) : c.toSectors.2 = Sector.zero := by
  apply Sector.ext
  rw [Packed8192.val_toSectors_snd]
  show c.val >>> 4096 = 0
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

end Silmaril.Proofs.Crypto.Blake3.Page.Packed
