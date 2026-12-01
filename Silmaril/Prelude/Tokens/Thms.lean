module

public import Silmaril.Prelude.Tokens.Defs
import Silmaril.Proofs.Prelude.Tokens.Basic
import Init.Data.List.Nat.TakeDrop

@[expose] public section
namespace Silmaril.KTokens

open Silmaril.ChunkSeq.Balanced

universe u
variable {τ : Type u}

@[simp] theorem toList_ofList (items : List τ) : (ofList items).toList = items :=
  Seq.toList_ofList items

@[simp] theorem ofList_toList (tokens : KTokens τ) : ofList tokens.toList = tokens :=
  Seq.ofList_toList tokens

theorem eq_of_toList_eq {left right : KTokens τ} (h : left.toList = right.toList) : left = right :=
  Seq.eq_of_toList_eq h

@[simp] theorem toList_empty : (empty : KTokens τ).toList = [] := rfl

theorem size_eq (tokens : KTokens τ) : tokens.size = tokens.toList.length := Seq.size_eq tokens

theorem get?_eq (tokens : KTokens τ) (index : Nat) : tokens.get? index = tokens.toList[index]? :=
  Seq.get?_eq tokens index

@[simp] theorem toList_push (tokens : KTokens τ) (token : τ) :
    (tokens.push token).toList = tokens.toList ++ [token] := Seq.toList_insert tokens token

@[simp] theorem toList_append (left right : KTokens τ) :
    (left ++ right).toList = left.toList ++ right.toList := Proofs.Prelude.Tokens.toList_append left right

theorem append_assoc (a b c : KTokens τ) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply eq_of_toList_eq
  simp [List.append_assoc]

@[simp] theorem empty_append (tokens : KTokens τ) : empty ++ tokens = tokens := by
  apply eq_of_toList_eq
  simp

@[simp] theorem append_empty (tokens : KTokens τ) : tokens ++ empty = tokens := by
  apply eq_of_toList_eq
  simp

@[simp] theorem toList_slice (tokens : KTokens τ) (offset count : Nat) :
    (tokens.slice offset count).toList = (tokens.toList.drop offset).take count := by
  simp only [KTokens.slice, Seq.toList_ofList]
  exact Proofs.Prelude.Tokens.window_eq tokens offset count

theorem size_slice (tokens : KTokens τ) (offset count : Nat) :
    (tokens.slice offset count).size = min count (tokens.size - offset) := by
  simp [size_eq]

theorem get?_slice (tokens : KTokens τ) (offset count index : Nat) :
    (tokens.slice offset count).get? index =
      if index < count then tokens.get? (offset + index) else none := by
  simp [get?_eq, List.getElem?_take, List.getElem?_drop]

theorem slice_full (tokens : KTokens τ) : tokens.slice 0 tokens.size = tokens := by
  apply eq_of_toList_eq
  simp [size_eq, List.take_of_length_le]

theorem slice_append_slice (tokens : KTokens τ) (index : Nat) :
    tokens.slice 0 index ++ tokens.slice index tokens.size = tokens := by
  apply eq_of_toList_eq
  have h : (tokens.toList.drop index).length ≤ tokens.toList.length := by simp [Nat.sub_le]
  simp [size_eq, List.take_of_length_le h]

-- Tree-guided window traversal: take, drop, splitAt, splice

@[simp] theorem toList_take (tokens : KTokens τ) (n : Nat) :
    (tokens.take n).toList = tokens.toList.take n :=
  Proofs.Prelude.Tokens.toList_take tokens n

@[simp] theorem toList_drop (tokens : KTokens τ) (n : Nat) :
    (tokens.drop n).toList = tokens.toList.drop n :=
  Proofs.Prelude.Tokens.toList_drop tokens n

@[simp] theorem toList_splitAt_fst (tokens : KTokens τ) (n : Nat) :
    (tokens.splitAt n).1.toList = tokens.toList.take n :=
  Proofs.Prelude.Tokens.toList_splitAt_fst tokens n

@[simp] theorem toList_splitAt_snd (tokens : KTokens τ) (n : Nat) :
    (tokens.splitAt n).2.toList = tokens.toList.drop n :=
  Proofs.Prelude.Tokens.toList_splitAt_snd tokens n

@[simp] theorem toList_splice (tokens : KTokens τ) (offset count : Nat) (replacement : KTokens τ) :
    (tokens.splice offset count replacement).toList =
      tokens.toList.take offset ++ replacement.toList ++ tokens.toList.drop (offset + count) :=
  Proofs.Prelude.Tokens.toList_splice tokens offset count replacement

/-- `take n` agrees with `slice 0 n`. -/
theorem take_eq_slice (tokens : KTokens τ) (n : Nat) :
    tokens.take n = tokens.slice 0 n := by
  apply eq_of_toList_eq; simp

/-- `drop n` agrees with `slice n tokens.size`. -/
theorem drop_eq_slice (tokens : KTokens τ) (n : Nat) :
    tokens.drop n = tokens.slice n tokens.size := by
  apply eq_of_toList_eq
  simp only [toList_drop, toList_slice, size_eq]
  exact (List.take_of_length_le (by simp [List.length_drop])).symm

/-- First projection of `splitAt` equals `take`. -/
theorem splitAt_fst (tokens : KTokens τ) (n : Nat) :
    (tokens.splitAt n).1 = tokens.take n := by
  apply eq_of_toList_eq; simp

/-- Second projection of `splitAt` equals `drop`. -/
theorem splitAt_snd (tokens : KTokens τ) (n : Nat) :
    (tokens.splitAt n).2 = tokens.drop n := by
  apply eq_of_toList_eq; simp

/-- `splitAt` then `++` is the identity. -/
theorem splitAt_append (tokens : KTokens τ) (n : Nat) :
    (tokens.splitAt n).1 ++ (tokens.splitAt n).2 = tokens := by
  apply eq_of_toList_eq
  simp [toList_append, List.take_append_drop]

/-- `splice` with `empty` replacement deletes the window. -/
theorem splice_empty (tokens : KTokens τ) (offset count : Nat) :
    tokens.splice offset count empty =
      ofList (tokens.toList.take offset ++ tokens.toList.drop (offset + count)) := by
  apply eq_of_toList_eq; simp

/-- `splice` covering the whole sequence replaces it. -/
theorem splice_full (tokens replacement : KTokens τ) :
    tokens.splice 0 tokens.size replacement = replacement := by
  apply eq_of_toList_eq
  simp [size_eq, List.take_of_length_le]

end Silmaril.KTokens
