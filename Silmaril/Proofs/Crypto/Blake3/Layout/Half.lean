module

public import Silmaril.Proofs.Crypto.Blake3.Layout.Span
public import Silmaril.Proofs.Crypto.Blake3.Layout.Paged
public import Silmaril.Proofs.Crypto.Blake3.Layout.Wide
public import Silmaril.Prelude.PackedNat.Log.Thms
import Silmaril.Proofs.Crypto.Blake3.Page.Packed
import Mathlib.Tactic

/-! # 512-byte pages: two pages per chunk

`half_cv`/`half_root`: in a left-balanced tree of sectors, a node of two sectors is one chunk and
larger nodes split like the chunk tree, so `halfOutput` folds to the existing chunk tree over
the paired chunks. `halfHash_eq_hashFold`: the digest is the specification's.
`halfOutput_wide`: `2 ^ (q + 1)` full sectors are one wide batch of `2 ^ q` chunks.
-/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Layout

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.PackedPage Silmaril.Crypto.Blake3.Layout

/-! ## Pairs -/

theorem pairVals_append_even : ∀ (a b : List Nat), a.length % 2 = 0 →
    pairVals (a ++ b) = pairVals a ++ pairVals b
  | [], b, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: a, b, h => by
    simp only [List.cons_append, pairVals, List.cons.injEq, true_and]
    exact pairVals_append_even a b (by simp at h; omega)

theorem length_pairVals : ∀ l : List Nat, (pairVals l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [pairVals]
  | _ :: _ :: l => by
    simp only [pairVals, List.length_cons, length_pairVals l]; omega

theorem head_eq {α : Type} [Inhabited α] : ∀ {n : Nat} (t : LBTree α n), head t = t.leaves[0]!
  | _, .leaf _ => rfl
  | _, .node _ l r => by
    rw [head, head_eq l, leaves_node, Page.Packed.getElem!_append_left' _ _
      (by rw [LBTree.length_leaves]; exact BinTree.leftLeaves_pos _)]

theorem leaves_one {α : Type} : ∀ {n : Nat} (t : LBTree α n), n = 1 → ∃ a, t.leaves = [a]
  | _, .leaf a, _ => ⟨a, rfl⟩
  | _, .node many _ _, h => absurd many (by omega)

theorem halfChunkVals_two {n : Nat} (many : 1 < n) (h2 : n = 2)
    (l : LBTree (PackedLog 9) (BinTree.leftLeaves n)) (r : LBTree (PackedLog 9) (n - BinTree.leftLeaves n)) :
    halfChunkVals (.node many l r) = [(PackedLog.join (head l) (head r)).val] := by
  subst h2
  obtain ⟨a, ha⟩ := leaves_one l rfl
  obtain ⟨b, hb⟩ := leaves_one r rfl
  rw [head_eq l, head_eq r, PackedLog.val_join]
  unfold halfChunkVals
  rw [leaves_node, ha, hb]
  rfl

theorem halfChunkVals_node {n : Nat} (many : 1 < n) (h2 : n ≠ 2)
    (l : LBTree (PackedLog 9) (BinTree.leftLeaves n)) (r : LBTree (PackedLog 9) (n - BinTree.leftLeaves n)) :
    halfChunkVals (.node many l r) = halfChunkVals l ++ halfChunkVals r := by
  unfold halfChunkVals
  rw [leaves_node, List.map_append, pairVals_append_even _ _ (by
    rw [List.length_map, LBTree.length_leaves, leftLeaves_pow]
    have : Nat.log2 (n - 1) ≠ 0 := by
      intro h0
      have := (Nat.log2_eq_iff (n := n - 1) (k := 0) (by omega)).1 h0
      omega
    obtain ⟨k, hk⟩ : ∃ k, Nat.log2 (n - 1) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero this).symm⟩
    rw [hk, Nat.pow_succ]; omega)]

theorem length_halfChunkVals {n : Nat} (t : LBTree (PackedLog 9) n) :
    (halfChunkVals t).length = (n + 1) / 2 := by
  unfold halfChunkVals; rw [length_pairVals, List.length_map, LBTree.length_leaves]

/-- The split of a node of `n ≥ 3` sectors, in chunks. -/
theorem half_counts {n : Nat} (many : 1 < n) (h2 : n ≠ 2) :
    let lL := BinTree.leftLeaves n
    lL % 2 = 0 ∧ 2 ≤ lL ∧ 1 < (n + 1) / 2 ∧ BinTree.leftLeaves ((n + 1) / 2) = lL / 2 ∧
      (lL + 1) / 2 = lL / 2 ∧ (n - lL + 1) / 2 = (n + 1) / 2 - lL / 2 := by
  intro lL
  have hb : Nat.log2 (n - 1) ≠ 0 := by
    intro h0
    have := (Nat.log2_eq_iff (n := n - 1) (k := 0) (by omega)).1 h0
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.log2 (n - 1) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hb).symm⟩
  have hlL : lL = 2 * 2 ^ k := by simp only [lL, leftLeaves_pow, hk, Nat.pow_succ]; ring
  obtain ⟨hlt, hle⟩ := leftLeaves_bounds many
  have hk2 := Nat.two_pow_pos k
  refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
  rw [hlL, show 2 * 2 ^ k / 2 = 2 ^ k by omega]
  exact leftLeaves_eq_of (by omega) (by omega)

theorem halfOutput_lt (root : Bool) (size : Nat) :
    ∀ {n : Nat} (t : LBTree (PackedLog 9) n) (o : Nat), halfOutput root size t o < 2 ^ 256
  | _, .leaf _, _ => Page.Packed.leafOutput_lt _ _ _ _
  | n, .node _ l r, o => by
    unfold halfOutput
    split
    · exact Page.Packed.leafOutput_lt _ _ _ _
    · exact (Page.Packed.parentNat_ofNat root (halfOutput_lt false size l o)
        (halfOutput_lt false size r _)).2

/-- The leaf of one chunk at an even sector offset. -/
theorem half_leaf (L : List Blake3Page) (size o v : Nat) (ho : o % 2 = 0)
    (hL : L.getD (o / 2) Blake3Page.zero = Blake3Page.ofNatWrap v) (root : Bool) :
    (cf L size (o / 2)).outputNat root = leafOutput root (o / 2) (min 1024 (size - 512 * o)) v := by
  rw [cf_apply, hL, show 1024 * (o / 2) = 512 * o by omega,
    outputNat_ofNatWrap _ _ _ _ (Nat.min_le_left _ _)]

/-- **A tree of sectors, as a subtree.** -/
theorem half_cv (L : List Blake3Page) (size : Nat) :
    ∀ {n : Nat} (t : LBTree (PackedLog 9) n) (o : Nat), o % 2 = 0 → 512 * (o + n - 1) < size →
    (∀ i < (n + 1) / 2, 1024 * (o / 2 + i) < size →
      L.getD (o / 2 + i) Blake3Page.zero = Blake3Page.ofNatWrap ((halfChunkVals t)[i]!)) →
    (BinTree.balanced (cf L size) ((n + 1) / 2) (o / 2)).fold PageChunk.cvSwar Swar.parentCVSwar =
      BitVec.ofNat 256 (halfOutput false size t o)
  | _, .leaf s, o, ho, hsz, hL => by
    rw [BinTree.balanced_of_le_one _ (by decide)]
    have h0 := hL 0 (by decide) (by omega)
    rw [Nat.add_zero] at h0
    show BitVec.ofNat 256 ((cf L size (o / 2)).outputNat false) = _
    rw [half_leaf L size o _ ho h0]
    rfl
  | n, .node many l r, o, ho, hsz, hL => by
    by_cases h2 : n = 2
    · subst h2
      rw [BinTree.balanced_of_le_one _ (by decide)]
      have h0 := hL 0 (by decide) (by omega)
      rw [Nat.add_zero, halfChunkVals_two many rfl] at h0
      show BitVec.ofNat 256 ((cf L size (o / 2)).outputNat false) = _
      rw [half_leaf L size o _ ho h0]
      simp only [halfOutput, ite_true]
      rfl
    · obtain ⟨hev, hge, hc1, hll, hcl, hcr⟩ := half_counts many h2
      obtain ⟨hlt, hle⟩ := leftLeaves_bounds many
      have hlen := length_halfChunkVals l
      rw [BinTree.balanced_of_one_lt _ hc1, hll]
      have hl := half_cv L size l o ho (by omega) (fun i hi hi' => by
        rw [hL i (by omega) hi', halfChunkVals_node many h2,
          Page.Packed.getElem!_append_left' _ _ (by omega)])
      have hr := half_cv L size r (o + BinTree.leftLeaves n) (by omega) (by omega) (fun i hi hi' => by
        rw [show (o + BinTree.leftLeaves n) / 2 + i = o / 2 + (BinTree.leftLeaves n / 2 + i) by omega]
          at hi' ⊢
        rw [hL _ (by omega) hi', halfChunkVals_node many h2]
        have := Page.Packed.getElem!_append_right' (halfChunkVals l) (halfChunkVals r) (j := i)
          (by rw [length_halfChunkVals]; omega)
        rw [hlen, hcl] at this
        exact congrArg _ this)
      rw [hcl] at hl
      rw [hcr, show (o + BinTree.leftLeaves n) / 2 = o / 2 + BinTree.leftLeaves n / 2 by omega] at hr
      simp only [BinTree.fold]
      rw [hl, hr, parentCVSwar_ofNat (halfOutput_lt _ _ _ _) (halfOutput_lt _ _ _ _)]
      simp only [halfOutput, h2, ite_false]

/-- **A tree of sectors, at the top.** -/
theorem half_root (L : List Blake3Page) (size : Nat) {n : Nat} (t : LBTree (PackedLog 9) n)
    (hsz : 512 * (n - 1) < size)
    (hL : ∀ i < (n + 1) / 2, 1024 * i < size →
      L.getD i Blake3Page.zero = Blake3Page.ofNatWrap ((halfChunkVals t)[i]!)) :
    pageTreeRootSwar (BinTree.balanced (cf L size) ((n + 1) / 2) 0) =
      BitVec.ofNat 256 (halfOutput true size t 0) := by
  cases t with
  | leaf s =>
    rw [BinTree.balanced_of_le_one _ (by decide)]
    have h0 := hL 0 (by decide) (by omega)
    show BitVec.ofNat 256 ((cf L size (0 / 2)).outputNat true) = _
    rw [half_leaf L size 0 _ rfl h0]
    rfl
  | node many l r =>
    by_cases h2 : n = 2
    · subst h2
      rw [BinTree.balanced_of_le_one _ (by decide)]
      have h0 := hL 0 (by decide) (by omega)
      rw [halfChunkVals_two many rfl] at h0
      show BitVec.ofNat 256 ((cf L size (0 / 2)).outputNat true) = _
      rw [half_leaf L size 0 _ rfl h0]
      simp only [halfOutput, ite_true]
      rfl
    · obtain ⟨hev, hge, hc1, hll, hcl, hcr⟩ := half_counts many h2
      obtain ⟨hlt, hle⟩ := leftLeaves_bounds many
      have hlen := length_halfChunkVals l
      rw [BinTree.balanced_of_one_lt _ hc1, hll]
      have hl := half_cv L size l 0 rfl (by omega) (fun i hi hi' => by
        rw [Nat.zero_div, Nat.zero_add] at hi' ⊢
        rw [hL i (by omega) hi', halfChunkVals_node many h2,
          Page.Packed.getElem!_append_left' _ _ (by omega)])
      have hr := half_cv L size r (BinTree.leftLeaves n) (by omega) (by omega) (fun i hi hi' => by
        rw [hL _ (by omega) hi', halfChunkVals_node many h2]
        have := Page.Packed.getElem!_append_right' (halfChunkVals l) (halfChunkVals r) (j := i)
          (by rw [length_halfChunkVals]; omega)
        rw [hlen, hcl] at this
        exact congrArg _ this)
      rw [hcl, Nat.zero_div] at hl
      rw [hcr] at hr
      unfold pageTreeRootSwar
      simp only [BinTree.foldRoot, Nat.zero_add]
      rw [hl, hr, (parent_ofNat true (halfOutput_lt _ _ _ _) (halfOutput_lt _ _ _ _)).1]
      simp only [halfOutput, h2, ite_false, Nat.zero_add]

/-! ## Bytes of the paired chunks -/

theorem unpack_pair {a : Nat} (ha : a < 2 ^ 4096) (b : Nat) :
    KBytes.unpack 1024 (a + 2 ^ 4096 * b) = KBytes.unpack 512 a ++ KBytes.unpack 512 b := by
  have e : (2 : Nat) ^ 4096 = 256 ^ 512 := by norm_num
  rw [show 1024 = 512 + 512 from rfl, Base256.unpack_add, e]
  rw [e] at ha
  congr 1
  · rw [← Base256.unpack_mod_pow 512 (a + _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem toListLE_log9 (x : PackedLog 9) : PackedNat.toListLE x = KBytes.unpack 512 x.val := by
  show KBytes.unpack ((8 * 2 ^ 9) / 8) x.val = _
  rw [show (8 * 2 ^ 9) / 8 = 512 by norm_num]

theorem flatMap_pairs : ∀ (vs : List (PackedLog 9)),
    ∃ extra : List UInt8, ((pairVals (vs.map PackedNat.val)).map Blake3Page.ofNatWrap).flatMap Blake3Page.toListLE =
      vs.flatMap PackedNat.toListLE ++ extra
  | [] => ⟨[], rfl⟩
  | [a] => ⟨KBytes.unpack 512 0, by
      simp only [List.map_cons, List.map_nil, pairVals, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, toListLE_ofNatWrap, toListLE_log9]
      have := unpack_pair a.isLt 0
      rw [Nat.mul_zero, Nat.add_zero] at this
      exact this⟩
  | a :: b :: vs => by
    obtain ⟨extra, h⟩ := flatMap_pairs vs
    refine ⟨extra, ?_⟩
    simp only [List.map_cons, pairVals, List.flatMap_cons, toListLE_ofNatWrap, toListLE_log9] at h ⊢
    rw [unpack_pair a.isLt, h]
    simp only [List.append_assoc]

theorem halfPagesOutput_lt (size : Nat) :
    ∀ {n : Nat} (pt : PageTree (PackedLog 9) n), halfPagesOutput size pt < 2 ^ 256
  | _, .empty => Page.Packed.chunkOutputNat_lt _ _ _ _
  | _, .tree t => halfOutput_lt _ _ t _

theorem half_pages_root (size : Nat) (L : List Blake3Page) :
    ∀ {n : Nat} (pt : PageTree (PackedLog 9) n), n = pageCount 512 size →
    (∀ i < (n + 1) / 2, 1024 * i < size →
      L.getD i Blake3Page.zero = Blake3Page.ofNatWrap ((pairVals (pt.toList.map PackedNat.val))[i]!)) →
    pageTreeRootSwar (BinTree.balanced (cf L size) (Silmaril.Crypto.Blake3.chunkCount 1024 size) 0) =
      BitVec.ofNat 256 (halfPagesOutput size pt)
  | _, .empty, hn, _ => by
    have hs : size = 0 := by
      unfold pageCount at hn
      rcases Nat.eq_zero_or_pos size with h | h
      · exact h
      · exfalso
        have : 1 ≤ (size + 512 - 1) / 512 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
        omega
    subst hs
    rw [show Silmaril.Crypto.Blake3.chunkCount 1024 0 = 1 from rfl,
      BinTree.balanced_of_le_one _ (le_refl 1)]
    show BitVec.ofNat 256 ((cf L 0 0).outputNat true) = BitVec.ofNat 256 (Swar.chunkOutputNat true 0 0 0)
    rw [cf_apply]
    unfold PageChunk.outputNat
    simp only [Nat.mul_zero, Nat.zero_sub, Nat.min_zero, show ¬ (1024 ≤ 0) by decide, ite_false]
    unfold Swar.chunkOutputNat
    have h1 : ∀ v : Nat, Nat.mod v 1 = 0 := fun v => Nat.mod_one v
    simp only [Nat.mul_zero, Nat.pow_zero]
    rw [h1, h1]
  | n, .tree t, hn, hL => by
    have hnpos : 0 < n := by
      have := LBTree.length_leaves t
      cases t with
      | leaf _ => decide
      | node many _ _ => omega
    unfold pageCount at hn
    have hlo : 512 * (n - 1) < size := by
      have h1 := (Nat.le_div_iff_mul_le (k := 512) (by decide)).1 (le_of_eq hn)
      omega
    have hhi : size ≤ 512 * n := by
      have h1 := Nat.lt_div_mul_add (a := size + 512 - 1) (b := 512) (by decide)
      rw [← hn] at h1
      omega
    have hcnt : Silmaril.Crypto.Blake3.chunkCount 1024 size = (n + 1) / 2 := by
      unfold Silmaril.Crypto.Blake3.chunkCount; omega
    rw [hcnt]
    exact half_root L size t hlo hL

/-- **The digest of a file of 512-byte pages is the specification's.** -/
theorem halfHash_eq_hashFold (x : PagedBytes (PackedLog 9)) :
    halfHash x = hashFold compress32 x.toBytes := by
  set L := (pairVals (x.pages.toList.map PackedNat.val)).map Blake3Page.ofNatWrap with hLdef
  have hn := length_toList x.pages
  have hpc : pageCount (2 ^ 9) x.size = pageCount 512 x.size := rfl
  have hlen : L.length = (x.size + 1023) / 1024 := by
    rw [hLdef, List.length_map, length_pairVals, List.length_map, hn, hpc]
    unfold pageCount; omega
  have valid : (PagedInput.mk 0 L x.size).Valid := hlen
  have hbytes : (PagedInput.mk 0 L x.size).bytes = x.toBytes := by
    obtain ⟨extra, h⟩ := flatMap_pairs x.pages.toList
    show (L.flatMap Blake3Page.toListLE).take x.size = (x.pages.toList.flatMap ByteView.bytes).take x.size
    rw [hLdef, h, List.take_append_of_le_length]
    · rfl
    · rw [List.length_flatMap]
      simp only [PackedNat.length_toListLE, List.map_const', List.sum_replicate, hn, hpc, smul_eq_mul]
      unfold pageCount
      have := Nat.lt_div_mul_add (a := x.size + 512 - 1) (b := 512) (by decide)
      omega
  rw [← hbytes, ← PagedInput.hashSwar_eq_hashFold valid rfl]
  unfold halfHash PagedInput.hashSwar
  rw [← Page.Packed.digestBytes_eq_unpack (halfPagesOutput_lt _ _)]
  congr 2
  symm
  show pageTreeRootSwar (BinTree.balanced (cf L x.size) (Silmaril.Crypto.Blake3.chunkCount 1024 x.size) 0) = _
  refine half_pages_root x.size L x.pages hpc (fun i hi _ => ?_)
  have hl : i < (pairVals (x.pages.toList.map PackedNat.val)).length := by
    rw [length_pairVals, List.length_map, hn]; exact hi
  rw [hLdef, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    Option.map_some, Option.getD_some, getElem!_pos _ i hl]

/-! ## Wide batches of sectors -/

theorem half_perfect (size : Nat) : ∀ {n : Nat} (t : LBTree (PackedLog 9) n) (q o off : Nat)
    (c : Nat → Nat), n = 2 ^ (q + 1) → o % 2 = 0 → 512 * (o + n) ≤ size →
    (∀ i < 2 ^ q, c (off + i) = Swar.chunkOutputNat false (o / 2 + i) 1024 ((halfChunkVals t)[i]!)) →
    halfOutput false size t o = Wide.perfectNat c q off
  | _, .leaf _, q, _, _, _, hn, _, _, _ => by
    have := Nat.two_pow_pos q; rw [Nat.pow_succ] at hn; omega
  | n, .node many l r, q, o, off, c, hn, ho, hs, hc => by
    by_cases h2 : n = 2
    · subst h2
      have hq : q = 0 := by
        rcases Nat.eq_zero_or_pos q with h | h
        · exact h
        · have := Nat.one_lt_two_pow (n := q) (by omega); rw [Nat.pow_succ] at hn; omega
      subst hq
      have h0 := hc 0 (by decide)
      rw [Nat.add_zero, Nat.add_zero, halfChunkVals_two many rfl] at h0
      simp only [halfOutput, ite_true, Wide.perfectNat, h0]
      rw [show min 1024 (size - 512 * o) = 1024 by omega, leafOutput_full]
      rfl
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; simp at hn; omega
        · omega⟩
      have hll : BinTree.leftLeaves n = 2 ^ (q' + 1) :=
        leftLeaves_eq_of (by rw [hn, Nat.pow_succ]; have := Nat.two_pow_pos (q' + 1); omega)
          (by rw [hn, Nat.pow_succ]; omega)
      have hnr : n - BinTree.leftLeaves n = 2 ^ (q' + 1) := by rw [hll, hn, Nat.pow_succ]; omega
      have hp : 2 ^ (q' + 1) = 2 * 2 ^ q' := by rw [Nat.pow_succ]; omega
      have hlen : (halfChunkVals l).length = 2 ^ q' := by
        rw [length_halfChunkVals, hll, hp]; omega
      simp only [halfOutput, h2, ite_false, Wide.perfectNat]
      rw [half_perfect size l q' o off c hll ho (by omega) (fun i hi => by
          rw [hc i (by rw [Nat.pow_succ]; omega), halfChunkVals_node many h2,
            Page.Packed.getElem!_append_left' _ _ (by omega)]),
        half_perfect size r q' (o + BinTree.leftLeaves n) (off + 2 ^ q') c hnr (by omega)
          (by rw [show o + BinTree.leftLeaves n + (n - BinTree.leftLeaves n) = o + n by omega]; exact hs)
          (fun i hi => by
            have h := hc (2 ^ q' + i) (by rw [Nat.pow_succ]; omega)
            rw [halfChunkVals_node many h2] at h
            have e := Page.Packed.getElem!_append_right' (halfChunkVals l) (halfChunkVals r) (j := i)
              (by rw [length_halfChunkVals]; rw [hnr, hp]; omega)
            rw [hlen] at e
            rw [e] at h
            rw [Nat.add_assoc, h, show (o + BinTree.leftLeaves n) / 2 + i = o / 2 + (2 ^ q' + i) by
              rw [hll, hp]; omega])]

/-- **`2 ^ (q + 1)` full sectors are one wide batch of `2 ^ q` chunks.** -/
theorem halfOutput_wide (size q : Nat) (t : LBTree (PackedLog 9) (2 ^ (q + 1))) (o : Nat)
    (ho : o % 2 = 0) (hs : 512 * (o + 2 ^ (q + 1)) ≤ size) :
    halfOutput false size t o = Wide.tree false q (o / 2) (halfChunkVals t) := by
  rw [Wide.tree_eq q (o / 2) (halfChunkVals t)
    (by rw [length_halfChunkVals, Nat.pow_succ]; omega)]
  exact half_perfect size t q o 0 _ rfl ho hs (fun i _ => by rw [Nat.zero_add])

end Silmaril.Proofs.Crypto.Blake3.Layout
