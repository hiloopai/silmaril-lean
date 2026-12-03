module

public import Silmaril.Crypto.Blake3.Layout.Defs
public import Silmaril.Crypto.Blake3.Page.Packed.Thms
public import Silmaril.Crypto.Blake3.Page.Swar.Thms
public import Silmaril.Crypto.Blake3.Chunk1024.Thms
public import Silmaril.Prelude.Sector.Digits.Thms
public import Silmaril.Prelude.Sector.Page.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms
import Silmaril.Proofs.Crypto.Blake3.Page.Packed
import Mathlib.Tactic

/-! # Page layouts: shared lemmas

Arithmetic of the left-balanced split, chunk leaves read from a page number, and list indexing
of uniform pieces.
-/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Layout

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.PackedPage

/-! ## The left-balanced split -/

theorem leftLeaves_eq_of {c a : Nat} (h1 : 2 ^ a < c) (h2 : c ≤ 2 * 2 ^ a) :
    BinTree.leftLeaves c = 2 ^ a := by
  unfold BinTree.leftLeaves
  rw [(Nat.log2_eq_iff (k := a) (by omega)).2 ⟨by omega, by rw [Nat.pow_succ]; omega⟩]

theorem leftLeaves_pow (n : Nat) : BinTree.leftLeaves n = 2 ^ Nat.log2 (n - 1) := rfl

theorem leftLeaves_bounds {n : Nat} (h : 1 < n) :
    BinTree.leftLeaves n < n ∧ n ≤ 2 * BinTree.leftLeaves n := by
  unfold BinTree.leftLeaves
  have h1 := Nat.log2_self_le (n := n - 1) (by omega)
  have h2 := Nat.lt_log2_self (n := n - 1)
  rw [Nat.pow_succ] at h2
  omega

/-! ## Leaves -/

theorem chunkOutputNat_mod (root : Bool) (i : Nat) {len : Nat} (h : len ≤ 1024) (v : Nat) :
    Swar.chunkOutputNat root i len (v % 2 ^ 8192) = Swar.chunkOutputNat root i len v := by
  rw [Swar.chunkOutputNat_unpack, Swar.chunkOutputNat_unpack, show (2 : Nat) ^ 8192 = 256 ^ 1024 by norm_num,
    Page.Packed.unpack_mod_of_le h]

theorem leafOutput_mod8192 (root : Bool) (i : Nat) {len : Nat} (h : len ≤ 1024) (v : Nat) :
    leafOutput root i len (v % 2 ^ 8192) = leafOutput root i len v := by
  unfold leafOutput
  split
  · rw [Chunk1024.compress1024_eq, Chunk1024.compress1024_eq]
    exact chunkOutputNat_mod root i (le_refl _) v
  · exact chunkOutputNat_mod root i h v

/-- A chunk held in `Blake3Page.ofNatWrap v` is `leafOutput` of `v`. -/
theorem outputNat_ofNatWrap (root : Bool) (i len v : Nat) (h : len ≤ 1024) :
    (PageChunk.mk i (Blake3Page.ofNatWrap v) len).outputNat root = leafOutput root i len v := by
  rw [← leafOutput_mod8192 root i h v]
  unfold PageChunk.outputNat leafOutput
  simp only
  split
  · rw [Swar.pageOutputNat_eq_chunkOutputNat, Blake3Page.toNat_ofNatWrap, Chunk1024.compress1024_eq]
  · rw [Blake3Page.toNat_ofNatWrap]

theorem cvSwar_ofNatWrap (i len v : Nat) (h : len ≤ 1024) :
    PageChunk.cvSwar (PageChunk.mk i (Blake3Page.ofNatWrap v) len) =
      BitVec.ofNat 256 (leafOutput false i len v) := by
  unfold PageChunk.cvSwar
  rw [outputNat_ofNatWrap false i len v h]

theorem parent_ofNat (root : Bool) {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    BitVec.ofNat 256 (Swar.parentNat root (BitVec.ofNat 256 a).toNat (BitVec.ofNat 256 b).toNat) =
      BitVec.ofNat 256 (Swar.parentNat root a b) ∧ Swar.parentNat root a b < 2 ^ 256 :=
  ⟨by rw [(Page.Packed.parentNat_ofNat root ha hb).1], (Page.Packed.parentNat_ofNat root ha hb).2⟩

theorem parentCVSwar_ofNat {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    Swar.parentCVSwar (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) =
      BitVec.ofNat 256 (Swar.parentNat false a b) :=
  (parent_ofNat false ha hb).1

/-! ## Uniform pieces -/

theorem getD_flatMap_uniform {α β : Type} [Inhabited α] (f : α → List β) (A : Nat)
    (hf : ∀ a, (f a).length = A) (d : β) :
    ∀ (l : List α) (i j : Nat), i < l.length → j < A →
      (l.flatMap f).getD (A * i + j) d = (f l[i]!).getD j d
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | a :: as, 0, j, _, hj => by
    rw [show (a :: as)[0]! = a from rfl, List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hf]; exact hj)]
  | a :: as, i + 1, j, hi, hj => by
    have ih := getD_flatMap_uniform f A hf d as i j (by simp at hi; omega) hj
    rw [show (a :: as)[i + 1]! = as[i]! from rfl]
    rw [List.getD_eq_getElem?_getD] at ih ⊢
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega), hf,
      show A * (i + 1) + j - A = A * i + j by rw [Nat.mul_succ]; omega, ih]

theorem getD_take_of_lt {α : Type} (l : List α) {m c : Nat} (h : c < m) (d : α) :
    (l.take m).getD c d = l.getD c d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem leaves_node {α : Type} {n : Nat} (many : 1 < n) (l : LBTree α (BinTree.leftLeaves n))
    (r : LBTree α (n - BinTree.leftLeaves n)) :
    (LBTree.node many l r).leaves = l.leaves ++ r.leaves := rfl

theorem leaf_index_left {α : Type} [Inhabited α] {n : Nat} (many : 1 < n)
    (l : LBTree α (BinTree.leftLeaves n)) (r : LBTree α (n - BinTree.leftLeaves n)) {i : Nat}
    (hi : i < BinTree.leftLeaves n) : (LBTree.node many l r).leaves[i]! = l.leaves[i]! := by
  rw [leaves_node, Page.Packed.getElem!_append_left' _ _ (by rw [LBTree.length_leaves]; exact hi)]

theorem leaf_index_right {α : Type} [Inhabited α] {n : Nat} (many : 1 < n)
    (l : LBTree α (BinTree.leftLeaves n)) (r : LBTree α (n - BinTree.leftLeaves n)) {i : Nat}
    (hi : i < n - BinTree.leftLeaves n) :
    (LBTree.node many l r).leaves[BinTree.leftLeaves n + i]! = r.leaves[i]! := by
  have := Page.Packed.getElem!_append_right' l.leaves r.leaves (j := i)
    (by rw [LBTree.length_leaves]; exact hi)
  rwa [LBTree.length_leaves] at this

end Silmaril.Proofs.Crypto.Blake3.Layout
