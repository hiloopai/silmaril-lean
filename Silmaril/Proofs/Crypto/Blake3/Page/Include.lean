module

public import Silmaril.Crypto.Blake3.Page.Include.Defs
public import Silmaril.Crypto.Blake3.Page.Paged.Thms
public import Silmaril.Crypto.Blake3.Page.Swar.Thms
public import Silmaril.Prelude.Paged.Thms
public import Silmaril.Prelude.Sector.Page.Thms
public import Silmaril.Prelude.BinTree.Thms
import Mathlib.Tactic

/-! Proofs for `Silmaril.Crypto.Blake3.Page.Include.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Page.Include

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Swar Silmaril.Crypto.Blake3.Include
  Silmaril.KBytes

/-! ## Zero padding from chunk numbers -/

theorem unpack_zero : ∀ k, unpack k 0 = List.replicate k (0 : UInt8)
  | 0 => rfl
  | k + 1 => by rw [unpack, Nat.zero_div, unpack_zero k]; rfl

theorem drop_unpack : ∀ k v i, (unpack k v).drop i = unpack (k - i) (v / 256 ^ i)
  | k, v, 0 => by simp
  | 0, v, i + 1 => by simp [unpack]
  | k + 1, v, i + 1 => by
    rw [unpack, List.drop_succ_cons, drop_unpack k (v / 256) i, Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm (256 ^ i) 256]
    simp

/-- A chunk below `2 ^ (8 · min 1024 size)` has only zero bytes from `size` on. -/
theorem drop_toListLE (c : Blake3Page) (size : Nat) (h : c.toNat < 2 ^ (8 * min 1024 size)) :
    c.toListLE.drop size = List.replicate (1024 - size) 0 := by
  rw [Blake3Page.toListLE_eq_unpack, drop_unpack]
  by_cases hs : size < 1024
  · rw [show min 1024 size = size by omega, Nat.pow_mul] at h
    rw [Nat.div_eq_of_lt h, unpack_zero]
  · rw [show 1024 - size = 0 by omega]; rfl

theorem drop_chunks : ∀ (size : Nat) (cs : List Blake3Page), chunksPadded size cs = true →
    size ≤ 1024 * cs.length →
    (cs.flatMap Blake3Page.toListLE).drop size = List.replicate (1024 * cs.length - size) 0
  | size, [], _, hle => by simp at hle; subst hle; rfl
  | size, c :: cs, h, hle => by
    simp only [chunksPadded, Bool.and_eq_true, Nat.blt_eq] at h
    simp only [List.length_cons] at hle
    rw [List.flatMap_cons, List.drop_append, Blake3Page.length_toListLE, drop_toListLE c size h.1,
      drop_chunks (size - 1024) cs h.2 (by omega), List.replicate_append_replicate, List.length_cons]
    exact congrArg (fun n => List.replicate n (0 : UInt8)) (by omega)

variable {P : Type} {width : Nat} [ByteView P width] [ChunkView P width]

theorem flatMap_bytes : ∀ ps : List P,
    ps.flatMap ByteView.bytes = (chunksOfPages ps).flatMap Blake3Page.toListLE
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, chunksOfPages, List.flatMap_cons, List.flatMap_append, ← chunksOfPages,
      ← flatMap_bytes ps, ChunkView.bytes_eq p, List.flatMap_map]
    rfl

theorem length_chunksOfPages : ∀ ps : List P, (chunksOfPages ps).length = ChunkView.count P * ps.length
  | [] => rfl
  | p :: ps => by
    rw [chunksOfPages, List.flatMap_cons, List.length_append, ← chunksOfPages, length_chunksOfPages ps,
      List.length_map, List.length_range, List.length_cons]
    ring

theorem zero_suffix_of_chunksPadded (size : Nat) (pages : PageTree P (pageCount width size))
    (h : chunksPadded size (chunksOfPages pages.toList) = true) :
    (pages.toList.flatMap ByteView.bytes).drop size =
      List.replicate (width * pageCount width size - size) 0 := by
  have hl := length_chunksOfPages pages.toList
  rw [PageTree.length_toList] at hl
  have hw : width = 1024 * ChunkView.count P := ChunkView.width_eq
  have hcap := Silmaril.le_mul_pageCount (ByteView.width_pos P) size
  rw [flatMap_bytes, drop_chunks size _ h (by rw [hl, ← Nat.mul_assoc, ← hw]; exact hcap), hl,
    ← Nat.mul_assoc, ← hw]

/-! ## Chunk chaining values in order -/

theorem cvsFrom_eq (first : Nat) : ∀ (ps : List Blake3Page) (j size : Nat),
    PagedInput.cvsFrom first j size ps = (List.range ps.length).map
      (fun i => PageChunk.cvSwar ⟨first + (j + i), ps.getD i Blake3Page.zero, min 1024 (size - 1024 * i)⟩)
  | [], _, _ => rfl
  | p :: ps, j, size => by
    rw [PagedInput.cvsFrom, cvsFrom_eq first ps (j + 1) (size - 1024), List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
    refine ⟨by simp only [Nat.add_zero, List.getD_cons_zero, Nat.mul_zero, Nat.sub_zero], ?_⟩
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, List.getD_cons_succ]
    rw [show j + 1 + i = j + (i + 1) by omega, show size - 1024 - 1024 * i = size - 1024 * (i + 1) by omega]

theorem chunkCVs_eq {x : PagedInput} (valid : x.Valid) :
    x.chunkCVs = (List.range x.chunkCount).map (fun j => (x.chunkAt j).cvSwar) := by
  unfold PagedInput.chunkCVs
  unfold PagedInput.Valid at valid
  split
  · next h =>
    rw [h, List.length_nil] at valid
    have hn : x.chunkCount = 1 := by
      simp only [PagedInput.chunkCount, Silmaril.Crypto.Blake3.chunkCount]; omega
    rw [hn]; rfl
  · next p ps h =>
    rw [← h, cvsFrom_eq]
    have hn : x.pages.length = x.chunkCount := by
      rw [h] at valid ⊢
      simp only [PagedInput.chunkCount, Silmaril.Crypto.Blake3.chunkCount, List.length_cons] at valid ⊢
      omega
    rw [hn]
    apply List.map_congr_left
    intro i _
    simp [PagedInput.chunkAt]

/-! ## The tree fold -/

theorem foldRange_eq {β : Type} (leaf : Nat → β) (node : β → β → β) :
    ∀ fuel n offset, n ≤ fuel + 1 →
      foldRange leaf node fuel n offset = (BinTree.balanced leaf n offset).fold id node
  | 0, n, offset, h => by
    rw [foldRange, BinTree.balanced_of_le_one leaf (by omega)]; rfl
  | fuel + 1, n, offset, h => by
    rw [foldRange]
    by_cases many : 1 < n
    · have := BinTree.leftLeaves_lt many
      have := BinTree.leftLeaves_pos n
      simp only [many, ↓reduceIte]
      rw [BinTree.balanced_of_one_lt leaf many, BinTree.fold,
        foldRange_eq leaf node fuel _ _ (by omega), foldRange_eq leaf node fuel _ _ (by omega)]
    · simp only [many, ↓reduceIte]
      rw [BinTree.balanced_of_le_one leaf (by omega)]; rfl

theorem fold_balanced {α β : Type} (f : Nat → α) (leaf : α → β) (node : β → β → β)
    {fuel n : Nat} (offset : Nat) (h : n ≤ fuel + 1) :
    (BinTree.balanced f n offset).fold leaf node = foldRange (leaf ∘ f) node fuel n offset := by
  rw [foldRange_eq _ _ _ _ _ h, ← BinTree.map_balanced, BinTree.fold_map]; rfl

theorem foldRange_congr {β : Type} {f g : Nat → β} (node : β → β → β) {fuel n offset : Nat}
    (hn : 0 < n) (hfuel : n ≤ fuel + 1) (same : ∀ i < n, f (offset + i) = g (offset + i)) :
    foldRange f node fuel n offset = foldRange g node fuel n offset := by
  rw [foldRange_eq f node fuel n offset hfuel, foldRange_eq g node fuel n offset hfuel,
    BinTree.balanced_congr n hn same]

/-- `foldRange` from offset `p` is `foldRange` of the shifted leaves from offset `0`. -/
theorem foldRange_shift {β : Type} (f g : Nat → β) (node : β → β → β) {fuel n p : Nat}
    (hn : 0 < n) (hfuel : n ≤ fuel + 1) (same : ∀ i < n, f i = g (p + i)) :
    foldRange f node fuel n 0 = foldRange g node fuel n p := by
  rw [foldRange_eq f node fuel n 0 hfuel, foldRange_eq g node fuel n p hfuel]
  congr 1
  exact BinTree.balanced_congr n hn (fun i hi => by simpa using same i hi)

theorem getD_zero_eq_headD : ∀ l : List O256, l.getD 0 0 = l.headD 0
  | [] => rfl
  | _ :: _ => rfl

theorem getD_take (l : List O256) {p i : Nat} (hi : i < p) : (l.take p).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_drop (l : List O256) (p i : Nat) : (l.drop p).getD i 0 = l.getD (p + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem foldList_eq (node : O256 → O256 → O256) :
    ∀ fuel (l : List O256), 0 < l.length → l.length ≤ fuel + 1 →
      foldList node fuel l = foldRange (fun j => l.getD j 0) node fuel l.length 0
  | 0, l, _, _ => by rw [foldList, foldRange, getD_zero_eq_headD]
  | fuel + 1, l, hpos, hle => by
    rw [foldList, foldRange]
    by_cases many : 1 < l.length
    · have := BinTree.leftLeaves_lt many
      have := BinTree.leftLeaves_pos l.length
      simp only [many, ↓reduceIte, Nat.zero_add]
      have ht : (l.take (BinTree.leftLeaves l.length)).length = BinTree.leftLeaves l.length := by
        simp; omega
      have hd : (l.drop (BinTree.leftLeaves l.length)).length = l.length - BinTree.leftLeaves l.length := by
        simp
      rw [foldList_eq node fuel _ (by omega) (by omega), foldList_eq node fuel _ (by omega) (by omega),
        ht, hd, foldRange_congr node (by omega) (by omega) (g := fun j => l.getD j 0)
          (fun i hi => getD_take l (by omega)),
        foldRange_shift _ (fun j => l.getD j 0) node (by omega) (by omega)
          (fun i _ => getD_drop l _ i)]
    · simp only [many, ↓reduceIte]
      rw [getD_zero_eq_headD]

theorem getD_of_map_range {f : Nat → O256} {n : Nat} {cvs : List O256}
    (h : (List.range n).map f = cvs) {j : Nat} (hj : j < n) : cvs.getD j 0 = f j := by
  subst h
  simp [List.getD_eq_getElem?_getD, hj]

/-- The root of the page-chunk tree from its chunk chaining values in order. -/
theorem pageTreeRootSwar_tree (x : PagedInput) {cvs : List O256}
    (h : (List.range x.chunkCount).map (fun j => (x.chunkAt j).cvSwar) = cvs) :
    pageTreeRootSwar x.tree = x.rootOfCVs cvs := by
  unfold PagedInput.tree PagedInput.rootOfCVs
  simp only
  by_cases many : 1 < x.chunkCount
  · have := BinTree.leftLeaves_lt many
    have := BinTree.leftLeaves_pos x.chunkCount
    have hlen : cvs.length = x.chunkCount := by rw [← h]; simp
    have ht : (cvs.take (BinTree.leftLeaves x.chunkCount)).length = BinTree.leftLeaves x.chunkCount := by
      simp; omega
    have hd : (cvs.drop (BinTree.leftLeaves x.chunkCount)).length =
        x.chunkCount - BinTree.leftLeaves x.chunkCount := by simp [hlen]
    simp only [many, ↓reduceIte]
    rw [BinTree.balanced_of_one_lt _ many, pageTreeRootSwar, BinTree.foldRoot,
      fold_balanced _ _ _ (fuel := x.chunkCount) _ (by omega),
      fold_balanced _ _ _ (fuel := x.chunkCount) _ (by omega),
      foldList_eq _ _ _ (by omega) (by omega), foldList_eq _ _ _ (by omega) (by omega), ht, hd,
      foldRange_congr _ (by omega) (by omega)
        (f := fun j => (cvs.take (BinTree.leftLeaves x.chunkCount)).getD j 0)
        (g := PageChunk.cvSwar ∘ x.chunkAt)
        (fun i hi => by rw [getD_take cvs (by omega)]; exact getD_of_map_range h (by omega)),
      foldRange_shift (fun j => (cvs.drop (BinTree.leftLeaves x.chunkCount)).getD j 0)
        (PageChunk.cvSwar ∘ x.chunkAt) _ (by omega) (by omega)
        (fun i hi => by rw [getD_drop]; exact getD_of_map_range h (by omega)), Nat.zero_add]
  · simp only [many, ↓reduceIte]
    rw [BinTree.balanced_of_le_one _ (by omega)]
    rfl

theorem hashSwar_of_cvs {x : PagedInput} {cvs : List O256} {root : O256} (valid : x.Valid)
    (hcvs : x.chunkCVs = cvs) (hroot : x.rootOfCVs cvs = root) :
    x.hashSwar = digestBytes root.toCV := by
  rw [PagedInput.hashSwar, pageTreeRootSwar_tree x ((chunkCVs_eq valid).symm.trans hcvs), hroot]

end Silmaril.Proofs.Crypto.Blake3.Page.Include
