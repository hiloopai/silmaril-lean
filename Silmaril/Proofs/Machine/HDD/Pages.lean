module

public import Silmaril.Machine.HDD.Pages.Defs
public import Silmaril.Machine.HDD.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms
public import Silmaril.Prelude.Paged.Defs
import Mathlib.Tactic

/-! # HDD files against a list of pages: proofs -/

@[expose] public section

namespace Silmaril.Proofs.Machine.HDD.Pages

open Silmaril Silmaril.Machine.HDD

theorem toList_toBytes {pageLog : Nat} (d : Sector pageLog) :
    (Sector.toBytes d).toList = PackedNat.toListLE d := by
  show KBytes.unpack (2 ^ pageLog) d.val = KBytes.unpack ((8 * 2 ^ pageLog) / 8) d.val
  congr 1; omega

theorem unpack_zero : ∀ k : Nat, KBytes.unpack k 0 = List.replicate k 0
  | 0 => rfl
  | k + 1 => by
    show UInt8.ofNat 0 :: KBytes.unpack k (0 / 256) = _
    rw [Nat.zero_div, unpack_zero k]; rfl

theorem flatMap_replicate_zero (P : Nat) : ∀ m : Nat,
    ((List.range m).flatMap fun _ => List.replicate P (0 : UInt8)) = List.replicate (m * P) 0
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_replicate_zero P m]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.replicate_append_replicate,
      Nat.succ_mul]

/-- The dense bytes of a tree are its physical pages in order. -/
theorem toList_eq_pages {pageLog : Nat} : ∀ {height : Nat} (t : Tree pageLog height),
    t.toList = (List.range (2 ^ height)).flatMap fun i => PackedNat.toListLE (t.readPage i)
  | h, .zero => by
    have hz : PackedNat.toListLE (PackedNat.zero : Sector pageLog) = List.replicate (2 ^ pageLog) 0 := by
      show KBytes.unpack ((8 * 2 ^ pageLog) / 8) 0 = _
      rw [unpack_zero]; congr 1; omega
    simp only [Tree.toList, Tree.readPage_zero, hz]
    rw [flatMap_replicate_zero, capacity]
  | _, .leaf d => by
    simp [Tree.toList, toList_toBytes, Tree.readPage_leaf]
  | h + 1, .branch l r => by
    rw [Tree.toList, toList_eq_pages l, toList_eq_pages r,
      show 2 ^ (h + 1) = 2 ^ h + 2 ^ h by rw [Nat.pow_succ]; omega, List.range_add, List.flatMap_append,
      List.flatMap_map]
    congr 1
    · apply List.flatMap_congr
      intro i hi
      rw [Tree.readPage_branch_left _ _ (List.mem_range.1 hi)]
    · apply List.flatMap_congr
      intro i _
      rw [Tree.readPage_branch_right _ _ (by omega), Nat.add_sub_cancel_left]

theorem pagesAgree_spec {pageLog height : Nat} (t : Tree pageLog height) :
    ∀ (ps : List (Sector pageLog)) (i : Nat), t.pagesAgree ps i = true →
      ∀ j < ps.length, t.readPage (i + j) = ps[j]!
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | p :: ps, i, h, j, hj => by
    simp only [Tree.pagesAgree, Bool.and_eq_true] at h
    cases j with
    | zero =>
      apply PackedNat.ext
      simpa using Nat.eq_of_beq_eq_true h.1
    | succ j =>
      have := pagesAgree_spec t ps (i + 1) h.2 j (by simp at hj; omega)
      rw [show i + (j + 1) = i + 1 + j by omega, this]
      rfl

theorem flatMap_range_eq {α : Type} [Inhabited α] (f : α → List UInt8) (g : Nat → α) :
    ∀ (ps : List α), (∀ j < ps.length, g j = ps[j]!) →
      ((List.range ps.length).flatMap fun i => f (g i)) = ps.flatMap f := by
  intro ps h
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    have h0 := h 0 (by simp)
    rw [h0]
    congr 1
    exact ih (fun i => g (i + 1)) (fun j hj => by
      rw [h (j + 1) (by simp; omega)]; rfl)

theorem length_flatMap_uniform {α : Type} (f : α → List UInt8) (P : Nat) (hf : ∀ a, (f a).length = P) :
    ∀ (ps : List α), (ps.flatMap f).length = P * ps.length
  | [] => by simp
  | p :: ps => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_uniform f P hf ps, List.length_cons,
      Nat.mul_succ]; omega

/-- **The logical bytes of an HDD file from a list of its pages.** -/
theorem toList_eq_of_pagesAgree {pageLog : Nat} (f : File pageLog) (ps : List (Sector pageLog))
    (hlen : ps.length = pageCount (2 ^ pageLog) f.byteLength) (hagree : f.root.pagesAgree ps 0 = true) :
    f.toList = (ps.flatMap PackedNat.toListLE).take f.byteLength := by
  have hP := Nat.two_pow_pos pageLog
  have hfit := f.fits
  have hn : ps.length ≤ 2 ^ f.height := by
    rw [hlen]; unfold pageCount; unfold capacity at hfit
    apply (Nat.div_le_iff_le_mul_add_pred hP).2
    have : f.byteLength + 2 ^ pageLog - 1 ≤ 2 ^ f.height * 2 ^ pageLog + (2 ^ pageLog - 1) := by omega
    linarith [Nat.mul_comm (2 ^ f.height) (2 ^ pageLog)]
  have hcover : f.byteLength ≤ 2 ^ pageLog * ps.length := by
    rw [hlen]; unfold pageCount
    have := Nat.lt_div_mul_add (a := f.byteLength + 2 ^ pageLog - 1) (b := 2 ^ pageLog) hP
    have e : (f.byteLength + 2 ^ pageLog - 1) / 2 ^ pageLog * 2 ^ pageLog =
        2 ^ pageLog * ((f.byteLength + 2 ^ pageLog - 1) / 2 ^ pageLog) := Nat.mul_comm _ _
    omega
  have hspec := pagesAgree_spec f.root ps 0 hagree
  unfold File.toList
  rw [toList_eq_pages, show 2 ^ f.height = ps.length + (2 ^ f.height - ps.length) by omega,
    List.range_add, List.flatMap_append, List.take_append_of_le_length]
  · congr 1
    exact flatMap_range_eq _ _ ps (fun j hj => by rw [← hspec j hj, Nat.zero_add])
  · rw [length_flatMap_uniform _ (2 ^ pageLog) (fun _ => by simp), List.length_range]
    exact hcover

end Silmaril.Proofs.Machine.HDD.Pages
