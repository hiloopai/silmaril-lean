module

public import Silmaril.Prelude.Tokens.Defs
import Init.Data.List.Lemmas

public section
namespace Silmaril.Proofs.Prelude.Tokens

open Silmaril.ChunkSeq.Balanced

universe u
variable {τ : Type u}

private theorem toList_foldl_push (tokens : KTokens τ) (items : List τ) :
    (items.foldl KTokens.push tokens).toList = tokens.toList ++ items := by
  induction items generalizing tokens with
  | nil => simp
  | cons item items ih =>
    have step : (tokens.push item).toList = tokens.toList ++ [item] :=
      Seq.toList_insert tokens item
    simp only [List.foldl_cons, ih, step, List.append_assoc, List.singleton_append]

theorem toList_append (left right : KTokens τ) : (left ++ right).toList = left.toList ++ right.toList :=
  toList_foldl_push left right.toList

-- Bridge: tree windowAcc [] equals list drop+take.
-- tokens.toList = tokens.val.toListOn .left = tokens.val.toList (orient .left = id).
private theorem window_eq (tokens : KTokens τ) (offset count : Nat) :
    tokens.val.windowAcc offset count [] =
      (tokens.toList.drop offset).take count := by
  have spec := Tree.windowAcc_spec tokens.property offset count []
  simpa using spec

-- Helper: take of exactly the remaining length is identity.
private theorem take_drop_full (l : List τ) (n : Nat) (h : n ≤ l.length) :
    (l.drop n).take (l.length - n) = l.drop n :=
  List.take_of_length_le (by simp [List.length_drop])

theorem toList_take (tokens : KTokens τ) (n : Nat) :
    (KTokens.take tokens n).toList = tokens.toList.take n := by
  simp only [KTokens.take, KTokens.ofList]
  rw [Seq.toList_ofList, window_eq]
  simp

theorem toList_drop (tokens : KTokens τ) (n : Nat) :
    (KTokens.drop tokens n).toList = tokens.toList.drop n := by
  simp only [KTokens.drop, KTokens.ofList]
  rw [Seq.toList_ofList, window_eq]
  have hlen : tokens.toList.length = tokens.size := (Seq.size_eq tokens).symm
  -- (tokens.toList.drop (min n tokens.size)).take (tokens.size - min n tokens.size)
  -- = tokens.toList.drop n
  cases Nat.le_or_lt n tokens.size with
  | inl h =>
    rw [min_eq_left h, take_drop_full _ _ (by omega)]
  | inr h =>
    rw [min_eq_right (Nat.le_of_lt h), Nat.sub_self, List.take_zero]
    exact (List.drop_of_length_le (by rw [← hlen]; exact Nat.le_of_lt h)).symm

theorem toList_splitAt_fst (tokens : KTokens τ) (n : Nat) :
    (KTokens.splitAt tokens n).1.toList = tokens.toList.take n := by
  simp only [KTokens.splitAt, KTokens.ofList]
  rw [Seq.toList_ofList, window_eq]
  simp

theorem toList_splitAt_snd (tokens : KTokens τ) (n : Nat) :
    (KTokens.splitAt tokens n).2.toList = tokens.toList.drop n := by
  simp only [KTokens.splitAt, KTokens.ofList]
  rw [Seq.toList_ofList, window_eq]
  have hlen : tokens.toList.length = tokens.size := (Seq.size_eq tokens).symm
  cases Nat.le_or_lt n tokens.size with
  | inl h =>
    rw [min_eq_left h, take_drop_full _ _ (by omega)]
  | inr h =>
    rw [min_eq_right (Nat.le_of_lt h), Nat.sub_self, List.take_zero]
    exact (List.drop_of_length_le (by rw [← hlen]; exact Nat.le_of_lt h)).symm

-- Helper: pre = tokens.toList.take offset (clamped)
private theorem splice_pre_eq (tokens : KTokens τ) (offset : Nat) :
    (tokens.toList.drop 0).take (min offset tokens.size) = tokens.toList.take offset := by
  simp only [List.drop_zero]
  have hlen : tokens.toList.length = tokens.size := (Seq.size_eq tokens).symm
  cases Nat.le_or_lt offset tokens.size with
  | inl h => rw [min_eq_left h]
  | inr h =>
    rw [min_eq_right (Nat.le_of_lt h)]
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by rw [← hlen]; omega)]

-- Helper: suf = tokens.toList.drop (offset + count) (clamped)
private theorem splice_suf_eq (tokens : KTokens τ) (offset count : Nat) :
    let sz  := tokens.size
    let off := min offset sz
    let lim := min (off + count) sz
    (tokens.toList.drop lim).take (sz - lim) = tokens.toList.drop (offset + count) := by
  simp only
  have hlen : tokens.toList.length = tokens.size := (Seq.size_eq tokens).symm
  set sz  := tokens.size with hszDef
  set off := min offset sz
  set lim := min (off + count) sz
  -- (drop lim).take (sz - lim) = drop lim (take of exactly remaining = identity)
  have step1 : (tokens.toList.drop lim).take (sz - lim) = tokens.toList.drop lim :=
    List.take_of_length_le (by simp [List.length_drop, hlen])
  rw [step1]
  cases Nat.le_or_lt (offset + count) sz with
  | inl hle =>
    -- offset ≤ offset+count ≤ sz, so off = offset, lim = offset+count
    have hoff_eq : off = offset := min_eq_left (by omega)
    have hlim_eq : lim = offset + count := by
      simp only [lim, hoff_eq]; exact min_eq_left hle
    rw [hlim_eq]
  | inr hgt =>
    -- offset+count > sz; both drop to []
    rw [List.drop_of_length_le (by rw [← hlen]; omega)]
    -- lim = sz: show sz ≤ off+count by cases on offset vs sz
    have hlim_sz : lim = sz := min_eq_right (by
      cases Nat.le_or_lt offset sz with
      | inl h => rw [min_eq_left h]; omega
      | inr h => rw [min_eq_right (Nat.le_of_lt h)]; omega)
    rw [hlim_sz, List.drop_of_length_le (by rw [← hlen])]

theorem toList_splice (tokens : KTokens τ) (offset count : Nat) (replacement : KTokens τ) :
    (KTokens.splice tokens offset count replacement).toList =
      tokens.toList.take offset ++ replacement.toList ++ tokens.toList.drop (offset + count) := by
  simp only [KTokens.splice, KTokens.ofList]
  rw [Seq.toList_ofList]
  simp only [List.append_assoc]
  rw [window_eq, window_eq]
  rw [splice_pre_eq, splice_suf_eq]

end Silmaril.Proofs.Prelude.Tokens
