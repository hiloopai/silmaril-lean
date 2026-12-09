module

public import Silmaril.Formats.Compression.Lossless.Analysis.Text.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Text

open Silmaril.Formats.Compression.Lossless.Analysis
open Silmaril.Formats.Compression.Lossless.Analysis.Text

theorem utf8ByteSize_ofList : ∀ l : List Char, (String.ofList l).utf8ByteSize = (l.map Char.utf8Size).sum
  | [] => by simp
  | c :: l => by
    have : String.ofList (c :: l) = String.singleton c ++ String.ofList l := by
      apply String.toList_inj.mp; simp
    rw [this, String.utf8ByteSize_append, String.utf8ByteSize_singleton, utf8ByteSize_ofList l]
    simp

theorem utf8Length_eq (s : String) : utf8Length s = s.utf8ByteSize := by
  unfold utf8Length
  conv => rhs; rw [← String.ofList_toList (s := s)]
  rw [utf8ByteSize_ofList]

theorem utf8Length_append (s t : String) : utf8Length (s ++ t) = utf8Length s + utf8Length t := by
  simp [utf8Length, String.toList_append]

theorem utf16Length_append (s t : String) : utf16Length (s ++ t) = utf16Length s + utf16Length t := by
  simp [utf16Length, String.toList_append]

theorem utf16Units_pos (c : Char) : 0 < utf16Units c := by
  unfold utf16Units; split <;> omega

theorem utf16Units_le_two (c : Char) : utf16Units c ≤ 2 := by
  unfold utf16Units; split <;> omega

theorem sum_bounds {f : Char → Nat} {k : Nat} (pos : ∀ c, 0 < f c) (le : ∀ c, f c ≤ k) :
    ∀ l : List Char, l.length ≤ (l.map f).sum ∧ (l.map f).sum ≤ k * l.length
  | [] => by simp
  | c :: l => by
    have ih := sum_bounds pos le l
    have := pos c
    have := le c
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem sum_eq_zero_iff {f : Char → Nat} (pos : ∀ c, 0 < f c) (l : List Char) :
    (l.map f).sum = 0 ↔ l = [] := by
  cases l with
  | nil => simp
  | cons c l =>
    have := pos c
    simp only [List.map_cons, List.sum_cons, reduceCtorEq, iff_false]
    omega

theorem utf8Length_bounds (s : String) : s.length ≤ utf8Length s ∧ utf8Length s ≤ 4 * s.length := by
  have := sum_bounds Char.utf8Size_pos Char.utf8Size_le_four s.toList
  simpa [utf8Length, String.length_toList] using this

theorem utf16Length_bounds (s : String) : s.length ≤ utf16Length s ∧ utf16Length s ≤ 2 * s.length := by
  have := sum_bounds utf16Units_pos utf16Units_le_two s.toList
  simpa [utf16Length, String.length_toList] using this

theorem utf8Length_eq_zero_iff (s : String) : utf8Length s = 0 ↔ s = "" := by
  rw [utf8Length, sum_eq_zero_iff Char.utf8Size_pos, String.toList_eq_nil_iff]

theorem utf16Length_eq_zero_iff (s : String) : utf16Length s = 0 ↔ s = "" := by
  rw [utf16Length, sum_eq_zero_iff utf16Units_pos, String.toList_eq_nil_iff]

theorem ascii_units {c : Char} (ascii : c.val ≤ 127) : c.utf8Size = 1 ∧ utf16Units c = 1 := by
  refine ⟨Char.utf8Size_eq_one_iff.mpr ascii, ?_⟩
  have : c.val.toNat ≤ 127 := ascii
  unfold utf16Units; split <;> omega

theorem supplementary_units {c : Char} (supp : 0xffff < c.val) : c.utf8Size = 4 ∧ utf16Units c = 2 := by
  refine ⟨Char.utf8Size_eq_four_iff.mpr supp, ?_⟩
  have : 0xffff < c.val.toNat := supp
  unfold utf16Units; split <;> omega

theorem bmp_utf16Units {c : Char} (bmp : c.val ≤ 0xffff) : utf16Units c = 1 := by
  have : c.val.toNat ≤ 0xffff := bmp
  unfold utf16Units; split <;> omega

theorem sum_const_of_forall {f : Char → Nat} {k : Nat} :
    ∀ {l : List Char}, (∀ c ∈ l, f c = k) → (l.map f).sum = k * l.length
  | [], _ => by simp
  | c :: l, h => by
    have := sum_const_of_forall (l := l) (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, h c (List.mem_cons_self ..)]
    omega

theorem ascii_lengths {s : String} (ascii : ∀ c ∈ s.toList, c.val ≤ 127) :
    utf8Length s = s.length ∧ utf16Length s = s.length := by
  constructor
  · have := sum_const_of_forall (f := Char.utf8Size) (fun c hc => (ascii_units (ascii c hc)).1)
    simpa [utf8Length, String.length_toList] using this
  · have := sum_const_of_forall (f := utf16Units) (fun c hc => (ascii_units (ascii c hc)).2)
    simpa [utf16Length, String.length_toList] using this

end Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Text
