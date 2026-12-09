module

public import Silmaril.Crypto.Blake3.Layout.Defs
public import Silmaril.Prelude.Paged.Thms
public import Silmaril.Prelude.Sector.Digits.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms
import Mathlib.Tactic

/-! # Page trees whose last page holds only the message's bytes

`zero_suffix_of_lastPadded`: when the last page's number is below `256 ^ k`, where `k` is the
number of message bytes in it, every byte after the message is zero. The kernel checks this with
one comparison instead of reading the padding.
-/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Layout

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Layout

theorem leaves_eq_last {α : Type} : ∀ {n : Nat} (t : LBTree α n),
    ∃ init : List α, t.leaves = init ++ [last t] ∧ init.length = n - 1
  | _, .leaf a => ⟨[], rfl, rfl⟩
  | n, .node many l r => by
    obtain ⟨init, h, hl⟩ := leaves_eq_last r
    refine ⟨l.leaves ++ init, ?_, ?_⟩
    · show l.leaves ++ r.leaves = _
      rw [h, List.append_assoc]; rfl
    · rw [List.length_append, LBTree.length_leaves, hl]
      have := BinTree.leftLeaves_lt many
      have := BinTree.leftLeaves_pos n
      have : 0 < n - BinTree.leftLeaves n := by omega
      omega

theorem unpack_zero : ∀ k : Nat, KBytes.unpack k 0 = List.replicate k 0
  | 0 => rfl
  | k + 1 => by
    show UInt8.ofNat 0 :: KBytes.unpack k (0 / 256) = _
    rw [Nat.zero_div, unpack_zero k]; rfl

theorem drop_unpack_of_lt {k w v : Nat} (hk : k ≤ w) (hv : v < 256 ^ k) :
    (KBytes.unpack w v).drop k = List.replicate (w - k) 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, w = k + m := ⟨w - k, by omega⟩
  rw [Base256.unpack_add, Nat.div_eq_of_lt hv, unpack_zero,
    List.drop_left' (by simp [KBytes.length_unpack])]
  congr 1; omega

theorem zero_suffix_of_lastPadded {h size : Nat} :
    ∀ (pt : PageTree (PackedLog h) (pageCount (2 ^ h) size)), lastPadded size pt = true →
    (pt.toList.flatMap (ByteView.bytes (self := logByteView h))).drop size =
      List.replicate (2 ^ h * pageCount (2 ^ h) size - size) 0 := by
  intro pt hp
  have hw := Nat.two_pow_pos h
  generalize hn : pageCount (2 ^ h) size = n at pt hp ⊢
  cases pt with
  | empty =>
    have : size = 0 := by
      unfold pageCount at hn
      rcases Nat.eq_zero_or_pos size with h0 | h0
      · exact h0
      · exfalso
        have : 1 ≤ (size + 2 ^ h - 1) / 2 ^ h := (Nat.le_div_iff_mul_le hw).2 (by omega)
        omega
    subst this; rfl
  | tree t =>
    have hnpos : 0 < n := by
      have := LBTree.length_leaves t
      cases t with
      | leaf _ => decide
      | node many _ _ => omega
    unfold pageCount at hn
    have hlo : 2 ^ h * (n - 1) < size := by
      have h1 := (Nat.le_div_iff_mul_le (k := 2 ^ h) hw).1 (le_of_eq hn.symm)
      have e : n * 2 ^ h = 2 ^ h * (n - 1) + 2 ^ h := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega
    have hhi : size ≤ 2 ^ h * n := by
      have h1 := Nat.lt_div_mul_add (a := size + 2 ^ h - 1) (b := 2 ^ h) hw
      rw [hn] at h1
      have e : n * 2 ^ h = 2 ^ h * n := by ring
      omega
    have e2 : 2 ^ h * n = 2 ^ h * (n - 1) + 2 ^ h := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    obtain ⟨init, hl, hlen⟩ := leaves_eq_last t
    have hv : (last t).val < 256 ^ (size - 2 ^ h * (n - 1)) := by
      simpa [lastPadded] using hp
    show (t.leaves.flatMap _).drop size = _
    have hinit : (init.flatMap (ByteView.bytes (self := logByteView h))).length = 2 ^ h * (n - 1) := by
      rw [List.length_flatMap]
      simp only [ByteView.length_bytes, List.map_const', List.sum_replicate, hlen, smul_eq_mul]
      ring
    rw [hl, List.flatMap_append, List.flatMap_singleton,
      List.drop_append, List.drop_eq_nil_of_le (by rw [hinit]; omega),
      List.nil_append]
    rw [show size - (init.flatMap (ByteView.bytes (self := logByteView h))).length = size - 2 ^ h * (n - 1)
      by rw [hinit]]
    show (KBytes.unpack ((8 * 2 ^ h) / 8) (last t).val).drop _ = _
    rw [show (8 * 2 ^ h) / 8 = 2 ^ h by omega, drop_unpack_of_lt (by omega) hv]
    congr 1
    omega

end Silmaril.Proofs.Crypto.Blake3.Layout
