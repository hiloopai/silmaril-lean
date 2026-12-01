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
    (tokens.slice offset count).toList = (tokens.toList.drop offset).take count := toList_ofList _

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

end Silmaril.KTokens
