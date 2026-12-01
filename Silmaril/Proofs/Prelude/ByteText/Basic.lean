module

public import Silmaril.Prelude.ByteText.Defs
import Init.Omega

@[expose] public section

namespace Silmaril.Proofs.Prelude.ByteText

open Silmaril.ByteText

theorem isWordByte_eq (b : UInt8) : isWordByte b = !isSpace b := rfl

theorem endsWord_cons (b : UInt8) (bs : List UInt8) :
    endsWord (b :: bs) = if bs = [] then isWordByte b else endsWord bs := by
  cases bs <;> simp [endsWord, List.getLast?_cons_cons]

theorem wordCountFrom_append (p : Bool) (xs ys : List UInt8) :
    wordCountFrom p (xs ++ ys) =
      wordCountFrom p xs + wordCountFrom (if xs = [] then p else endsWord xs) ys := by
  induction xs generalizing p with
  | nil => simp [wordCountFrom]
  | cons x xs ih =>
    simp only [List.cons_append, wordCountFrom, ih, endsWord_cons, reduceCtorEq, ite_false]
    cases xs <;> simp [Nat.add_assoc]

theorem wordCountFrom_false (ys : List UInt8) :
    wordCountFrom false ys = wordCountFrom true ys + (if startsWord ys then 1 else 0) := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    simp only [wordCountFrom, startsWord, List.head?_cons, Option.any_some, isWordByte_eq,
      Bool.or_false, Bool.or_true, ite_true]
    by_cases hs : isSpace y = true <;> simp [hs] <;> omega

theorem wordCount_append (xs ys : List UInt8) :
    wordCount (xs ++ ys) + (if endsWord xs && startsWord ys then 1 else 0) =
      wordCount xs + wordCount ys := by
  simp only [wordCount, wordCountFrom_append]
  by_cases hx : xs = []
  · subst hx; simp [endsWord]
  · simp only [hx, ite_false]
    cases endsWord xs
    · simp
    · rw [wordCountFrom_false ys]; simp; omega

theorem startsWord_append (xs ys : List UInt8) :
    startsWord (xs ++ ys) = if xs = [] then startsWord ys else startsWord xs := by
  cases xs <;> simp [startsWord]

theorem endsWord_append (xs ys : List UInt8) :
    endsWord (xs ++ ys) = if ys = [] then endsWord xs else endsWord ys := by
  by_cases hy : ys = []
  · simp [hy]
  · simp [endsWord, hy, List.getLast?_append]
    cases h : ys.getLast? <;> simp_all [List.getLast?_eq_none_iff]

private theorem wordsAux_length (bs : List UInt8) (p : Bool) :
    (wordsAux bs).2.length + (if (wordsAux bs).1.isEmpty || p then 0 else 1) =
      wordCountFrom p bs := by
  induction bs generalizing p with
  | nil => simp [wordsAux, wordCountFrom]
  | cons b bs ih =>
    have h0 := ih false
    have h1 := ih true
    simp only [wordsAux, wordCountFrom, isWordByte_eq]
    by_cases hs : isSpace b = true <;> by_cases he : (wordsAux bs).1.isEmpty = true <;>
      cases p <;> simp_all <;> omega

theorem length_words (bs : List UInt8) : (words bs).length = wordCount bs := by
  have h := wordsAux_length bs false
  simp only [words, wordCount] at *
  by_cases he : (wordsAux bs).1.isEmpty = true <;> simp_all <;> omega

private theorem wordsAux_flatten (bs : List UInt8) :
    (wordsAux bs).1 ++ (wordsAux bs).2.flatten = bs.filter isWordByte := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [wordsAux, List.filter_cons, isWordByte_eq]
    by_cases hs : isSpace b = true
    · by_cases he : (wordsAux bs).1.isEmpty = true
      · simp_all [List.isEmpty_iff]
      · simp [hs, he, ← ih]
    · simp [hs, ← ih]

theorem flatten_words (bs : List UInt8) : (words bs).flatten = bs.filter isWordByte := by
  rw [← wordsAux_flatten]
  simp only [words]
  by_cases he : (wordsAux bs).1.isEmpty = true <;> simp_all [List.isEmpty_iff]

private theorem wordsAux_mem (bs : List UInt8) :
    (∀ b ∈ (wordsAux bs).1, isWordByte b) ∧
      ∀ w ∈ (wordsAux bs).2, w ≠ [] ∧ ∀ b ∈ w, isWordByte b := by
  induction bs with
  | nil => simp [wordsAux]
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [wordsAux]
    by_cases hs : isSpace b = true
    · by_cases he : (wordsAux bs).1.isEmpty = true
      · simp only [hs, he, ite_true]
        exact ⟨by simp, h2⟩
      · simp only [hs, he, ite_true]
        refine ⟨by simp, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨by simpa [List.isEmpty_iff] using he, h1⟩
        · exact h2 w hw
    · simp only [hs]
      refine ⟨?_, h2⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simpa [isWordByte_eq] using hs
      · exact h1 c hc

theorem mem_words (bs w : List UInt8) (h : w ∈ words bs) :
    w ≠ [] ∧ ∀ b ∈ w, isWordByte b := by
  obtain ⟨h1, h2⟩ := wordsAux_mem bs
  simp only [words] at h
  by_cases he : (wordsAux bs).1.isEmpty = true
  · simp only [he, ite_true] at h
    exact h2 w h
  · simp only [he] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by simpa [List.isEmpty_iff] using he, h1⟩
    · exact h2 w h

private theorem linesAux_flatten (bs : List UInt8) :
    (linesAux bs).1 ++ (linesAux bs).2.flatten = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [linesAux]
    split
    · simp_all
    · simp [ih]

theorem flatten_lines (bs : List UInt8) : (lines bs).flatten = bs := by
  simpa [lines] using linesAux_flatten bs

private theorem linesAux_length (bs : List UInt8) :
    (linesAux bs).2.length = bs.count 0x0A := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [linesAux, List.count_cons]
    split <;> simp_all

theorem length_lines (bs : List UInt8) : (lines bs).length = bs.count 0x0A + 1 := by
  simp [lines, linesAux_length]

private theorem linesAux_wordCount (bs : List UInt8) (p : Bool) :
    wordCountFrom p bs =
      wordCountFrom p (linesAux bs).1 + ((linesAux bs).2.map wordCount).sum := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [linesAux]
    split
    · rename_i h
      have hs : isSpace b = true := by simp at h; subst h; decide
      simp [wordCountFrom, hs, isWordByte_eq, wordCount, ih false]
    · simp [wordCountFrom, ih (isWordByte b), Nat.add_assoc]

theorem sum_wordCount_lines (bs : List UInt8) :
    ((lines bs).map wordCount).sum = wordCount bs := by
  simp [lines, wordCount, linesAux_wordCount bs false]

theorem sum_length_lineWords (bs : List UInt8) :
    ((lineWords bs).map List.length).sum = wordCount bs := by
  rw [← sum_wordCount_lines]
  simp [lineWords, List.map_map, Function.comp_def, length_words]

end Silmaril.Proofs.Prelude.ByteText
