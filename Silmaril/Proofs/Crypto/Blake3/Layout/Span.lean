module

public import Silmaril.Proofs.Crypto.Blake3.Layout.Basic
import Silmaril.Proofs.Crypto.Blake3.Page.Packed
import Mathlib.Tactic

/-! # Pages of `2 ^ g` chunks are subtrees of the chunk tree

`span_cv`/`span_root`: the chunks of one page, cut at the end of the message, fold (in the
existing chunk tree `BinTree.balanced PagedInput.chunkAt`) to `spanOutput`. `tree_cv`/`tree_root`:
a left-balanced tree of such pages folds to `treeOutput`, because its split is the chunk tree's.
-/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Layout

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.PackedPage Silmaril.Crypto.Blake3.Layout

/-- The chunk function of the existing chunk tree over the chunk list `L`. -/
abbrev cf (L : List Blake3Page) (size : Nat) : Nat → PageChunk := PagedInput.chunkAt ⟨0, L, size⟩

theorem cf_apply (L : List Blake3Page) (size i : Nat) :
    cf L size i = ⟨i, L.getD i Blake3Page.zero, min 1024 (size - 1024 * i)⟩ := by
  simp [PagedInput.chunkAt]

theorem spanOutput_lt (root : Bool) (size : Nat) : ∀ g first v, spanOutput root size g first v < 2 ^ 256
  | 0, _, _ => Page.Packed.leafOutput_lt _ _ _ _
  | g + 1, first, v => by
    unfold spanOutput
    split
    · exact spanOutput_lt root size g first v
    · exact (Page.Packed.parentNat_ofNat root (spanOutput_lt false size g first v)
        (spanOutput_lt false size g _ _)).2

/-- **One page, as a subtree.** -/
theorem span_cv (L : List Blake3Page) (size : Nat) : ∀ (g first v : Nat), 1024 * first < size →
    (∀ j < 2 ^ g, 1024 * (first + j) < size →
      L.getD (first + j) Blake3Page.zero = Blake3Page.ofNatWrap (v >>> (8192 * j))) →
    (BinTree.balanced (cf L size) (min (2 ^ g) (pageCount 1024 (size - 1024 * first))) first).fold
        PageChunk.cvSwar Swar.parentCVSwar = BitVec.ofNat 256 (spanOutput false size g first v)
  | 0, first, v, hpos, hL => by
    have hc : min (2 ^ 0) (pageCount 1024 (size - 1024 * first)) = 1 := by
      unfold pageCount; simp; omega
    rw [hc, BinTree.balanced_of_le_one _ (le_refl 1)]
    have h0 := hL 0 (by decide) (by omega)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at h0
    show PageChunk.cvSwar (cf L size first) = _
    rw [cf_apply, h0, cvSwar_ofNatWrap _ _ _ (Nat.min_le_left _ _)]
    rfl
  | g + 1, first, v, hpos, hL => by
    have hp : 2 ^ (g + 1) = 2 * 2 ^ g := by rw [Nat.pow_succ]; omega
    have hgpos := Nat.two_pow_pos g
    by_cases hs : size ≤ 1024 * (first + 2 ^ g)
    · have hc : min (2 ^ (g + 1)) (pageCount 1024 (size - 1024 * first)) =
          min (2 ^ g) (pageCount 1024 (size - 1024 * first)) := by
        unfold pageCount; rw [hp]; omega
      rw [hc, span_cv L size g first v hpos (fun j hj hj' => hL j (by omega) hj')]
      simp only [spanOutput, hs, ite_true]
    · have hc1 : 1 < min (2 ^ (g + 1)) (pageCount 1024 (size - 1024 * first)) := by
        unfold pageCount; rw [hp]; omega
      have hll : BinTree.leftLeaves (min (2 ^ (g + 1)) (pageCount 1024 (size - 1024 * first))) =
          2 ^ g := leftLeaves_eq_of (by unfold pageCount; rw [hp]; omega)
            (by unfold pageCount; rw [hp]; omega)
      rw [BinTree.balanced_of_one_lt _ hc1, hll]
      have hcl : 2 ^ g = min (2 ^ g) (pageCount 1024 (size - 1024 * first)) := by
        unfold pageCount; omega
      have hcr : min (2 ^ (g + 1)) (pageCount 1024 (size - 1024 * first)) - 2 ^ g =
          min (2 ^ g) (pageCount 1024 (size - 1024 * (first + 2 ^ g))) := by
        unfold pageCount; rw [hp]; omega
      have hl := span_cv L size g first v hpos (fun j hj hj' => hL j (by omega) hj')
      have hr := span_cv L size g (first + 2 ^ g) (v >>> (8192 * 2 ^ g)) (by omega)
        (fun j hj hj' => by
          rw [Nat.add_assoc, hL (2 ^ g + j) (by omega) (by omega), ← Nat.shiftRight_add,
            Nat.mul_add])
      simp only [BinTree.fold]
      rw [hcr]
      rw [← hcl] at hl
      rw [hl, hr, parentCVSwar_ofNat (spanOutput_lt _ _ _ _ _) (spanOutput_lt _ _ _ _ _)]
      simp only [spanOutput, hs, ite_false]

/-- **One page, at the top.** -/
theorem span_root (L : List Blake3Page) (size : Nat) : ∀ (g v : Nat), 0 < size →
    (∀ j < 2 ^ g, 1024 * j < size →
      L.getD j Blake3Page.zero = Blake3Page.ofNatWrap (v >>> (8192 * j))) →
    pageTreeRootSwar (BinTree.balanced (cf L size) (min (2 ^ g) (pageCount 1024 size)) 0) =
      BitVec.ofNat 256 (spanOutput true size g 0 v)
  | 0, v, hpos, hL => by
    have hc : min (2 ^ 0) (pageCount 1024 size) = 1 := by unfold pageCount; simp; omega
    rw [hc, BinTree.balanced_of_le_one _ (le_refl 1)]
    have h0 := hL 0 (by decide) (by omega)
    simp only [Nat.mul_zero, Nat.shiftRight_zero] at h0
    show BitVec.ofNat 256 ((cf L size 0).outputNat true) = _
    rw [cf_apply, h0, outputNat_ofNatWrap _ _ _ _ (Nat.min_le_left _ _)]
    rfl
  | g + 1, v, hpos, hL => by
    have hp : 2 ^ (g + 1) = 2 * 2 ^ g := by rw [Nat.pow_succ]; omega
    have hgpos := Nat.two_pow_pos g
    by_cases hs : size ≤ 1024 * (0 + 2 ^ g)
    · have hc : min (2 ^ (g + 1)) (pageCount 1024 size) = min (2 ^ g) (pageCount 1024 size) := by
        unfold pageCount; rw [hp]; omega
      rw [hc, span_root L size g v hpos (fun j hj hj' => hL j (by omega) hj')]
      simp only [spanOutput, hs, ite_true]
    · have hc1 : 1 < min (2 ^ (g + 1)) (pageCount 1024 size) := by
        unfold pageCount; rw [hp]; omega
      have hll : BinTree.leftLeaves (min (2 ^ (g + 1)) (pageCount 1024 size)) = 2 ^ g :=
        leftLeaves_eq_of (by unfold pageCount; rw [hp]; omega) (by unfold pageCount; rw [hp]; omega)
      rw [BinTree.balanced_of_one_lt _ hc1, hll]
      have hcl : 2 ^ g = min (2 ^ g) (pageCount 1024 (size - 1024 * 0)) := by
        unfold pageCount; omega
      have hcr : min (2 ^ (g + 1)) (pageCount 1024 size) - 2 ^ g =
          min (2 ^ g) (pageCount 1024 (size - 1024 * (0 + 2 ^ g))) := by
        unfold pageCount; rw [hp]; omega
      have hl := span_cv L size g 0 v hpos (fun j hj hj' => by
        rw [Nat.zero_add] at hj' ⊢; exact hL j (by omega) hj')
      have hr := span_cv L size g (0 + 2 ^ g) (v >>> (8192 * 2 ^ g)) (by omega)
        (fun j hj hj' => by
          rw [Nat.zero_add, hL (2 ^ g + j) (by omega) (by omega), ← Nat.shiftRight_add,
            Nat.mul_add])
      unfold pageTreeRootSwar
      simp only [BinTree.foldRoot]
      rw [hcr]
      rw [← hcl] at hl
      rw [hl, hr, (parent_ofNat true (spanOutput_lt _ _ _ _ _) (spanOutput_lt _ _ _ _ _)).1]
      simp only [spanOutput, hs, ite_false]

theorem treeOutput_lt (root : Bool) (g size : Nat) :
    ∀ {n : Nat} (t : LBTree (PackedLog (g + 10)) n) (o : Nat), treeOutput root g size t o < 2 ^ 256
  | _, .leaf _, _ => spanOutput_lt _ _ _ _ _
  | _, .node _ l r, o => (Page.Packed.parentNat_ofNat root (treeOutput_lt false g size l o)
      (treeOutput_lt false g size r _)).2

/-- The arithmetic of one node of a page tree: its chunk count splits like its page count. -/
theorem node_counts {g A n o size : Nat} (hA : A = 2 ^ g) (many : 1 < n)
    (hsz : 1024 * (A * (o + n - 1)) < size) :
    let c := min (A * n) (pageCount 1024 (size - 1024 * (A * o)))
    1 < c ∧ BinTree.leftLeaves c = A * BinTree.leftLeaves n ∧
      A * BinTree.leftLeaves n = min (A * BinTree.leftLeaves n) (pageCount 1024 (size - 1024 * (A * o))) ∧
      c - A * BinTree.leftLeaves n = min (A * (n - BinTree.leftLeaves n))
        (pageCount 1024 (size - 1024 * (A * (o + BinTree.leftLeaves n)))) ∧
      A * o + A * BinTree.leftLeaves n = A * (o + BinTree.leftLeaves n) := by
  intro c
  obtain ⟨hlt, hle⟩ := leftLeaves_bounds many
  have hApos : 0 < A := by rw [hA]; exact Nat.two_pow_pos g
  set lL := BinTree.leftLeaves n with hlL
  have e1 : A * (o + n - 1) = A * o + A * (n - 1) := by rw [← Nat.mul_add]; congr 1; omega
  have e2 : A * (n - lL) = A * n - A * lL := Nat.mul_sub A n lL
  have e3 : A * (o + lL) = A * o + A * lL := Nat.mul_add A o lL
  have e4 : A * lL ≤ A * (n - 1) := Nat.mul_le_mul_left A (by omega)
  have e5 : A * n ≤ 2 * (A * lL) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 A, Nat.mul_assoc]; exact Nat.mul_le_mul_left A hle
  have e6 : A * (n - 1) + A = A * n := by rw [← Nat.mul_succ]; congr 1; omega
  have e7 : A ≤ A * lL := Nat.le_mul_of_pos_right A (by rw [hlL, leftLeaves_pow]; exact Nat.two_pow_pos _)
  have hpow : A * lL = 2 ^ (g + Nat.log2 (n - 1)) := by rw [hA, hlL, leftLeaves_pow, Nat.pow_add]
  rw [e3]
  have hc : A * lL < c ∧ c ≤ 2 * (A * lL) := by
    simp only [c]; unfold pageCount; omega
  refine ⟨by omega, ?_, by unfold pageCount; omega, ?_, rfl⟩
  · rw [hpow] at hc ⊢; exact leftLeaves_eq_of hc.1 hc.2
  · rw [e2]; simp only [c]; unfold pageCount; omega

/-- **A tree of pages, as a subtree.** -/
theorem tree_cv (L : List Blake3Page) (size g : Nat) :
    ∀ {n : Nat} (t : LBTree (PackedLog (g + 10)) n) (o : Nat),
    1024 * (2 ^ g * (o + n - 1)) < size →
    (∀ i < n, ∀ j < 2 ^ g, 1024 * (2 ^ g * (o + i) + j) < size →
      L.getD (2 ^ g * (o + i) + j) Blake3Page.zero =
        Blake3Page.ofNatWrap (t.leaves[i]!.val >>> (8192 * j))) →
    (BinTree.balanced (cf L size) (min (2 ^ g * n) (pageCount 1024 (size - 1024 * (2 ^ g * o))))
        (2 ^ g * o)).fold PageChunk.cvSwar Swar.parentCVSwar =
      BitVec.ofNat 256 (treeOutput false g size t o)
  | _, .leaf p, o, hsz, hL => by
    rw [Nat.mul_one]
    exact span_cv L size g (2 ^ g * o) p.val (by simpa using hsz) (fun j hj hj' => by
      have := hL 0 (by decide) j hj (by simpa using hj')
      simpa [LBTree.leaves, LBTree.toBinTree, BinTree.leaves] using this)
  | n, .node many l r, o, hsz, hL => by
    obtain ⟨hc1, hll, hcl, hcr, ho⟩ := node_counts (g := g) rfl many hsz
    obtain ⟨hlt, hle⟩ := leftLeaves_bounds many
    rw [BinTree.balanced_of_one_lt _ hc1, hll]
    have hl := tree_cv L size g l o (by
        have : 2 ^ g * (o + BinTree.leftLeaves n - 1) ≤ 2 ^ g * (o + n - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega)
      (fun i hi j hj hj' => by
        rw [hL i (by omega) j hj hj', leaf_index_left many l r hi])
    have hr := tree_cv L size g r (o + BinTree.leftLeaves n) (by
        rw [show o + BinTree.leftLeaves n + (n - BinTree.leftLeaves n) - 1 = o + n - 1 by omega]
        exact hsz)
      (fun i hi j hj hj' => by
        rw [show o + BinTree.leftLeaves n + i = o + (BinTree.leftLeaves n + i) by omega] at hj' ⊢
        rw [hL _ (by omega) j hj hj', leaf_index_right many l r hi])
    simp only [BinTree.fold]
    rw [hcr, ho]
    rw [← hcl] at hl
    rw [hl, hr, parentCVSwar_ofNat (treeOutput_lt _ _ _ _ _) (treeOutput_lt _ _ _ _ _)]
    rfl

/-- **A tree of pages, at the top.** -/
theorem tree_root (L : List Blake3Page) (size g : Nat) {n : Nat}
    (t : LBTree (PackedLog (g + 10)) n) (hsz : 1024 * (2 ^ g * (n - 1)) < size)
    (hL : ∀ i < n, ∀ j < 2 ^ g, 1024 * (2 ^ g * i + j) < size →
      L.getD (2 ^ g * i + j) Blake3Page.zero = Blake3Page.ofNatWrap (t.leaves[i]!.val >>> (8192 * j))) :
    pageTreeRootSwar (BinTree.balanced (cf L size) (min (2 ^ g * n) (pageCount 1024 size)) 0) =
      BitVec.ofNat 256 (treeOutput true g size t 0) := by
  cases t with
  | leaf p =>
    rw [Nat.mul_one]
    exact span_root L size g p.val (by omega) (fun j hj hj' => by
      have := hL 0 (by decide) j hj (by simpa using hj')
      simpa [LBTree.leaves, LBTree.toBinTree, BinTree.leaves] using this)
  | node many l r =>
    have hsz' : 1024 * (2 ^ g * (0 + n - 1)) < size := by simpa using hsz
    obtain ⟨hc1, hll, hcl, hcr, ho⟩ := node_counts (g := g) (o := 0) rfl many hsz'
    obtain ⟨hlt, hle⟩ := leftLeaves_bounds many
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add] at hc1 hll hcl hcr ho
    rw [BinTree.balanced_of_one_lt _ hc1, hll]
    have hl := tree_cv L size g l 0 (by
        have : 2 ^ g * (0 + BinTree.leftLeaves n - 1) ≤ 2 ^ g * (0 + n - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega)
      (fun i hi j hj hj' => by
        rw [Nat.zero_add] at hj' ⊢
        rw [hL i (by omega) j hj hj', leaf_index_left many l r hi])
    have hr := tree_cv L size g r (BinTree.leftLeaves n) (by
        rw [show BinTree.leftLeaves n + (n - BinTree.leftLeaves n) - 1 = n - 1 by omega]
        exact hsz)
      (fun i hi j hj hj' => by
        rw [hL _ (by omega) j hj hj', leaf_index_right many l r hi])
    simp only [Nat.mul_zero, Nat.sub_zero] at hl
    unfold pageTreeRootSwar
    simp only [BinTree.foldRoot, Nat.zero_add]
    rw [hcr]
    rw [← hcl] at hl
    rw [hl, hr, (parent_ofNat true (treeOutput_lt _ _ _ _ _) (treeOutput_lt _ _ _ _ _)).1]
    simp only [treeOutput, Nat.zero_add]

end Silmaril.Proofs.Crypto.Blake3.Layout
