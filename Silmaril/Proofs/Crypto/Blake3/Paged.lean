module

public import Silmaril.Crypto.Blake3.Paged.Defs
public import Silmaril.Crypto.Blake3.Swar.Thms
public import Silmaril.Prelude.BinTree.Thms
public import Silmaril.Prelude.Bytes.Digits.Thms
public import Silmaril.Crypto.Blake3.O256.Thms
import Mathlib.Tactic

/-! Proofs for `Silmaril.Crypto.Blake3.Paged.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Paged

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Swar
  Silmaril.Crypto.Blake3.Paged Silmaril.KBytes

/-! ## Digits (local copies; the originals are in another topic's proof modules) -/

theorem drop_unpack' : ∀ k v i, (unpack k v).drop i = unpack (k - i) (v / 256 ^ i)
  | k, v, 0 => by simp
  | 0, v, i + 1 => by simp [unpack]
  | k + 1, v, i + 1 => by
    rw [unpack, List.drop_succ_cons, drop_unpack' k (v / 256) i, Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm (256 ^ i) 256]
    simp

theorem take_unpack' : ∀ k v j, (unpack k v).take j = unpack (min j k) v
  | k, v, 0 => by simp [unpack]
  | 0, v, j + 1 => by simp [unpack]
  | k + 1, v, j + 1 => by
    rw [unpack, List.take_succ_cons, take_unpack' k (v / 256) j, Nat.add_min_add_right, unpack]

theorem unpack_mod' : ∀ k v, unpack k (v % 256 ^ k) = unpack k v
  | 0, _ => rfl
  | k + 1, v => by
    have h1 : UInt8.ofNat (v % 256 ^ (k + 1)) = UInt8.ofNat v := by
      have : v % 256 ^ (k + 1) % 256 = v % 256 := by
        rw [Nat.pow_succ, Nat.mod_mul_left_mod]
      apply UInt8.toNat.inj
      simp
    have h2 : v % 256 ^ (k + 1) / 256 = v / 256 % 256 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul_right_div_self]
    simp only [unpack, h1, h2, unpack_mod' k]

/-! ## Page bytes -/

theorem chunksBytes_zero (c : Nat) : ∀ cs, chunksBytes c 0 cs = []
  | [] => rfl
  | _ :: cs => by simp [chunksBytes, unpack, chunksBytes_zero c cs]

theorem length_chunksBytes (c : Nat) : ∀ n cs, (chunksBytes c n cs).length = min n (c * cs.length)
  | _, [] => by simp [chunksBytes]
  | n, _ :: cs => by
    simp only [chunksBytes, List.length_append, length_unpack, length_chunksBytes c _ cs,
      List.length_cons]
    rw [Nat.mul_succ]
    omega

theorem drop_chunksBytes (c : Nat) :
    ∀ i n cs, (chunksBytes c n cs).drop (c * i) = chunksBytes c (n - c * i) (cs.drop i)
  | 0, n, cs => by simp
  | _ + 1, _, [] => by simp [chunksBytes]
  | i + 1, n, x :: xs => by
    rw [chunksBytes, List.drop_succ_cons, Nat.mul_succ, Nat.add_comm (c * i) c, ← List.drop_drop]
    by_cases h : c ≤ n
    · rw [List.drop_append_of_le_length (by simp [length_unpack]; omega),
        show (unpack (min c n) x).drop c = [] by simp [length_unpack], List.nil_append,
        drop_chunksBytes c i (n - c) xs]
      congr 1; omega
    · have hz : n - c = 0 := by omega
      rw [hz, chunksBytes_zero, List.append_nil, List.drop_drop,
        show n - (c + c * i) = 0 by omega, chunksBytes_zero]
      apply List.drop_eq_nil_of_le
      simp [length_unpack]

theorem getD_eq_of_drop {cs : List Nat} {i x : Nat} {rest : List Nat} (h : cs.drop i = x :: rest) :
    cs.getD i 0 = x := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]; rfl

/-- Chunk `j` of the logical bytes, read from page `j / 4`. -/
theorem chunk_bytes {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) (j : Nat) :
    ((bytes len pages).drop (1024 * j)).take 1024 = unpack (chunkLen len j) (chunkVal pages j) := by
  have hj : 1024 * j = 4096 * (j / 4) + 1024 * (j % 4) := by omega
  have hk : j % 4 < 4 := Nat.mod_lt _ (by omega)
  have hv : chunkVal pages j = pages.getD (j / 4) 0 / 256 ^ (1024 * (j % 4)) := by
    rw [chunkVal, show Nat.mul 8192 (j % 4) = 8 * (1024 * (j % 4)) by simp only [Nat.mul_eq]; omega]
    show (pages.getD (j / 4) 0) >>> (8 * (1024 * (j % 4))) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  have hlen : chunkLen len j = min 1024 (len - 4096 * (j / 4) - 1024 * (j % 4)) := by
    simp only [chunkLen, Nat.min_def, Nat.sub_eq, Nat.mul_eq]; rw [hj, Nat.sub_sub]
  rw [bytes, hj, ← List.drop_drop, drop_chunksBytes, hlen, hv]
  generalize hd : pages.drop (j / 4) = rest
  cases rest with
  | nil =>
    have : pages.length ≤ j / 4 := by simpa using hd
    rw [show len - 4096 * (j / 4) = 0 by omega]
    simp [chunksBytes, unpack]
  | cons x rest =>
    rw [getD_eq_of_drop hd, chunksBytes]
    by_cases hfull : 4096 ≤ len - 4096 * (j / 4)
    · rw [List.drop_append_of_le_length (by simp [length_unpack]; omega), List.take_append_of_le_length
        (by simp [length_unpack]; omega), drop_unpack', take_unpack']
      congr 1; omega
    · rw [show len - 4096 * (j / 4) - 4096 = 0 by omega, chunksBytes_zero, List.append_nil,
        drop_unpack', take_unpack']
      congr 1; omega

theorem chunkAt_bytes {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) (j : Nat) :
    chunkAt 1024 0 (bytes len pages) j = ⟨j, unpack (chunkLen len j) (chunkVal pages j)⟩ := by
  rw [chunkAt, chunk_bytes hL, Nat.zero_add]

theorem chunkOutputNat_mod (root : Bool) (chunk n v : Nat) :
    chunkOutputNat root chunk n (v % 256 ^ n) = chunkOutputNat root chunk n v := by
  unfold chunkOutputNat
  congr 1
  show v % 256 ^ n % 2 ^ (8 * n) = v % 2 ^ (8 * n)
  rw [show (256 : Nat) ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul], Nat.mod_mod]

theorem chunkCVSwar_unpack (j n v : Nat) :
    chunkCVSwar ⟨j, unpack n v⟩ = BitVec.ofNat 256 (chunkOutputNat false j n v) := by
  rw [chunkCVSwar]
  simp only [length_unpack, leVal_unpack, chunkOutputNat_mod]

theorem leafCV_eq {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) (j : Nat) :
    leafCV len pages j = chunkCV compress32 (chunkAt 1024 0 (bytes len pages) j) := by
  rw [← chunkCVSwar_eq, chunkAt_bytes hL, chunkCVSwar_unpack, leafCV]

theorem length_bytes {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) :
    (bytes len pages).length = len := by
  rw [bytes, length_chunksBytes]; omega

theorem le_of_padded : ∀ {len : Nat} {pages : List Nat}, padded len pages = true →
    len ≤ 4096 * pages.length
  | len, [], h => by simp [padded] at h; omega
  | len, _ :: pages, h => by
    simp only [padded, Bool.and_eq_true, Nat.blt_eq] at h
    have := le_of_padded h.2
    simp only [List.length_cons]
    omega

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

theorem fold_chunkTree {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) (m offset : Nat) :
    (BinTree.balanced (chunkAt 1024 0 (bytes len pages)) m offset).fold chunkCVSwar parentCVSwar =
      (BinTree.balanced (leafCV len pages) m offset).fold id parentCVSwar := by
  have h : chunkCVSwar ∘ chunkAt 1024 0 (bytes len pages) = leafCV len pages := by
    funext j
    simp only [Function.comp, chunkAt_bytes hL, chunkCVSwar_unpack, leafCV]
  rw [← h, ← BinTree.map_balanced, BinTree.fold_map]
  rfl

theorem rootOutputSwar_chunkTree {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) :
    rootOutputSwar (chunkTree 1024 0 (bytes len pages)) = rootOf len pages (leafCV len pages) := by
  rw [chunkTree, length_bytes hL, rootOf]
  simp only
  by_cases many : 1 < chunkCount 1024 len
  · have := BinTree.leftLeaves_lt many
    simp only [many, ↓reduceIte]
    rw [BinTree.balanced_of_one_lt _ many, rootOutputSwar, BinTree.foldRoot,
      fold_chunkTree hL, fold_chunkTree hL, foldRange_eq _ _ _ _ _ (by omega),
      foldRange_eq _ _ _ _ _ (by omega), Nat.zero_add]
  · simp only [many, ↓reduceIte]
    rw [BinTree.balanced_of_le_one _ (by omega), rootOutputSwar, BinTree.foldRoot,
      chunkAt_bytes hL]
    simp only [length_unpack, leVal_unpack, chunkOutputNat_mod]

theorem hashFold_eq_rootOf {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) :
    hashFold compress32 (bytes len pages) = digestBytes (rootOf len pages (leafCV len pages)).toCV := by
  rw [hashFold, ← rootOutputSwar_chunkTree hL, rootOutputSwar_eq, O256.toCV_toO256]

/-! ## Congruence: chaining values from a list -/

theorem getD_of_map_range {f : Nat → O256} {n : Nat} {cvs : List O256}
    (h : (List.range n).map f = cvs) {j : Nat} (hj : j < n) : cvs.getD j 0 = f j := by
  subst h
  simp [List.getD_eq_getElem?_getD, hj]

theorem foldRange_congr {β : Type} {f g : Nat → β} (node : β → β → β) {fuel n offset : Nat}
    (hn : 0 < n) (hfuel : n ≤ fuel + 1) (same : ∀ i < n, f (offset + i) = g (offset + i)) :
    foldRange f node fuel n offset = foldRange g node fuel n offset := by
  rw [foldRange_eq f node fuel n offset hfuel, foldRange_eq g node fuel n offset hfuel,
    BinTree.balanced_congr n hn same]

/-! ## The list fold -/

theorem getD_zero_eq_headD : ∀ l : List O256, l.getD 0 0 = l.headD 0
  | [] => rfl
  | _ :: _ => rfl

theorem getD_take (l : List O256) {p i : Nat} (hi : i < p) : (l.take p).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_drop (l : List O256) (p i : Nat) : (l.drop p).getD i 0 = l.getD (p + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- `foldRange` from offset `p` is `foldRange` of the shifted leaves from offset `0`. -/
theorem foldRange_shift {β : Type} (f g : Nat → β) (node : β → β → β) {fuel n p : Nat}
    (hn : 0 < n) (hfuel : n ≤ fuel + 1) (same : ∀ i < n, f i = g (p + i)) :
    foldRange f node fuel n 0 = foldRange g node fuel n p := by
  rw [foldRange_eq f node fuel n 0 hfuel, foldRange_eq g node fuel n p hfuel]
  congr 1
  exact BinTree.balanced_congr n hn (fun i hi => by simpa using same i hi)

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

theorem rootOfList_eq {len : Nat} {pages : List Nat} {cvs : List O256}
    (h : (List.range (chunkCount 1024 len)).map (leafCV len pages) = cvs) :
    rootOfList len pages cvs = rootOf len pages (leafCV len pages) := by
  unfold rootOfList rootOf
  simp only
  by_cases many : 1 < chunkCount 1024 len
  · have := BinTree.leftLeaves_lt many
    have := BinTree.leftLeaves_pos (chunkCount 1024 len)
    have hlen : cvs.length = chunkCount 1024 len := by rw [← h]; simp
    simp only [many, ↓reduceIte]
    have ht : (cvs.take (BinTree.leftLeaves (chunkCount 1024 len))).length =
        BinTree.leftLeaves (chunkCount 1024 len) := by simp; omega
    have hd : (cvs.drop (BinTree.leftLeaves (chunkCount 1024 len))).length =
        chunkCount 1024 len - BinTree.leftLeaves (chunkCount 1024 len) := by simp [hlen]
    rw [foldList_eq _ _ _ (by omega) (by omega), foldList_eq _ _ _ (by omega) (by omega), ht, hd,
      foldRange_congr _ (by omega) (by omega)
        (f := fun j => (cvs.take (BinTree.leftLeaves (chunkCount 1024 len))).getD j 0)
        (g := leafCV len pages)
        (fun i hi => by rw [getD_take cvs (by omega)]; exact getD_of_map_range h (by omega)),
      foldRange_shift (fun j => (cvs.drop (BinTree.leftLeaves (chunkCount 1024 len))).getD j 0)
        (leafCV len pages) _ (by omega) (by omega)
        (fun i hi => by rw [getD_drop]; exact getD_of_map_range h (by omega))]
  · simp only [many, ↓reduceIte]

end Silmaril.Proofs.Crypto.Blake3.Paged
