module

public import Silmaril.Formats.Rasl.Url.Defs

@[expose] public section

/-! Splitting and encoding lemmas for the bounded URL profile. -/

namespace Silmaril.Proofs.Formats.Rasl.Url

open Silmaril.Formats.Rasl.Url

variable {α : Type} [BEq α] [LawfulBEq α]

theorem splitFirst_of_not_mem {c : α} :
    ∀ {xs : List α}, (∀ x ∈ xs, x ≠ c) → splitFirst c xs = (xs, none)
  | [], _ => rfl
  | x :: xs, h => by
    have hx : (x == c) = false := beq_false_of_ne (h x (by simp))
    simp [splitFirst, hx, splitFirst_of_not_mem (xs := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem splitFirst_append_cons {c : α} {after : List α} :
    ∀ {before : List α}, (∀ x ∈ before, x ≠ c) →
      splitFirst c (before ++ c :: after) = (before, some after)
  | [], _ => by simp [splitFirst]
  | x :: xs, h => by
    have hx : (x == c) = false := beq_false_of_ne (h x (by simp))
    simp [splitFirst, hx, splitFirst_append_cons (before := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem splitLast_of_not_mem {c : α} {xs : List α} (h : ∀ x ∈ xs, x ≠ c) :
    splitLast c xs = (none, xs) := by
  simp [splitLast, splitFirst_of_not_mem (xs := xs.reverse) (by simpa using h)]

theorem splitAll_of_not_mem {c : α} : ∀ {xs : List α}, (∀ x ∈ xs, x ≠ c) → splitAll c xs = [xs]
  | [], _ => rfl
  | x :: xs, h => by
    have hx : (x == c) = false := beq_false_of_ne (h x (by simp))
    simp [splitAll, hx, splitAll_of_not_mem (xs := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem splitAll_append_cons {c : α} {after : List α} :
    ∀ {before : List α}, (∀ x ∈ before, x ≠ c) →
      splitAll c (before ++ c :: after) = before :: splitAll c after
  | [], _ => by simp [splitAll]
  | x :: xs, h => by
    have hx : (x == c) = false := beq_false_of_ne (h x (by simp))
    simp [splitAll, hx, splitAll_append_cons (before := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem percentEncode_of_forall {inSet : Char → Bool} :
    ∀ {xs : List Char}, (∀ x ∈ xs, inSet x = false) → percentEncode inSet xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp [percentEncode, h x (by simp), percentEncode_of_forall (xs := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem percentDecode_of_not_mem :
    ∀ {xs : List UInt8}, (∀ x ∈ xs, x ≠ 0x25) → percentDecode xs = xs
  | [], _ => by simp [percentDecode]
  | x :: xs, h => by
    have hx : (x == 0x25) = false := beq_false_of_ne (h x (by simp))
    unfold percentDecode
    simp [hx, percentDecode_of_not_mem (xs := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem preprocess_of_forall {xs : List Char} (h : ∀ x ∈ xs, isC0ControlOrSpace x = false) :
    preprocess xs = xs := by
  have tabs : ∀ x ∈ xs, isTabOrNewline x = false := by
    intro x hx
    have := h x hx
    simp only [isC0ControlOrSpace, decide_eq_false_iff_not, Nat.not_le] at this
    simp only [isTabOrNewline, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rintro rfl <;> simp at this
  have drop : ∀ ys : List Char, (∀ y ∈ ys, isC0ControlOrSpace y = false) →
      ys.dropWhile isC0ControlOrSpace = ys := by
    intro ys hys
    cases ys with
    | nil => rfl
    | cons y ys => simp [List.dropWhile, hys y (by simp)]
  unfold preprocess
  rw [drop xs h, drop xs.reverse (by simpa using h), List.reverse_reverse]
  exact List.filter_eq_self.mpr (fun x hx => by simp [tabs x hx])

omit [LawfulBEq α] in
theorem splitAll_eq_splitOn {c : α} : ∀ xs : List α, splitAll c xs = xs.splitOn c
  | [] => by simp [splitAll, List.splitOn_nil]
  | x :: xs => by
    rw [List.splitOn_cons_eq_ite_modifyHead, splitAll, splitAll_eq_splitOn xs]
    split
    · rfl
    · cases h : xs.splitOn c with
      | nil => exact absurd h (List.splitOn_ne_nil _ _)
      | cons piece pieces => rfl

end Silmaril.Proofs.Formats.Rasl.Url
