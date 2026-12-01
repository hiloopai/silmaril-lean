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

-- Bridge: tokens.toList = tokens.val.toList for KTokens (left-packed Seq).
-- KTokens.toList = Seq.toList = toListOn .left = Side.orient .left tree.toList = tree.toList.
private theorem toList_eq_val_toList (tokens : KTokens τ) :
    tokens.toList = tokens.val.toList := by
  simp only [KTokens.toList, Seq.toList, Tree.toListOn, Side.orient]

-- Local helper: (KTokens.ofList items).toList = items.
-- Avoids the KTokens.toList/Seq.toList mismatch when using Seq.toList_ofList directly.
private theorem ktokens_toList_ofList (items : List τ) :
    (KTokens.ofList items).toList = items := by
  simp only [KTokens.ofList, KTokens.toList]
  exact Seq.toList_ofList items

-- Bridge: tree windowAcc [] equals list drop+take.
theorem window_eq (tokens : KTokens τ) (offset count : Nat) :
    tokens.val.windowAcc offset count [] =
      (tokens.toList.drop offset).take count := by
  rw [toList_eq_val_toList]
  have spec := Tree.windowAcc_spec tokens.property offset count []
  simp only [List.append_nil] at spec
  exact spec

-- Helper: take of exactly the remaining length is identity.
private theorem take_drop_full (l : List τ) (n : Nat) (_ : n ≤ l.length) :
    (l.drop n).take (l.length - n) = l.drop n :=
  List.take_of_length_le (by simp [List.length_drop])

theorem toList_take (tokens : KTokens τ) (n : Nat) :
    (KTokens.take tokens n).toList = tokens.toList.take n := by
  simp only [KTokens.take, KTokens.slice, ktokens_toList_ofList, window_eq, List.drop_zero]

theorem toList_drop (tokens : KTokens τ) (n : Nat) :
    (KTokens.drop tokens n).toList = tokens.toList.drop n := by
  simp only [KTokens.drop, KTokens.slice, ktokens_toList_ofList, window_eq]
  have hlen : tokens.toList.length = tokens.size := (Seq.size_eq tokens).symm
  by_cases h : n ≤ tokens.size
  · rw [Nat.min_eq_left h, ← hlen]
    exact take_drop_full _ _ (by omega)
  · have h' : tokens.size ≤ n := Nat.le_of_lt (Nat.lt_of_not_le h)
    rw [Nat.min_eq_right h', Nat.sub_self, List.take_zero]
    exact (List.drop_eq_nil_of_le (by omega)).symm

theorem toList_splitAt_fst (tokens : KTokens τ) (n : Nat) :
    (KTokens.splitAt tokens n).1.toList = tokens.toList.take n := by
  simp only [KTokens.splitAt]
  exact toList_take tokens n

theorem toList_splitAt_snd (tokens : KTokens τ) (n : Nat) :
    (KTokens.splitAt tokens n).2.toList = tokens.toList.drop n := by
  simp only [KTokens.splitAt]
  exact toList_drop tokens n

-- Helper: pre = tokens.toList.take offset (clamped)
private theorem splice_pre_eq (tokens : KTokens τ) (offset : Nat) :
    (tokens.toList.drop 0).take (min offset tokens.size) = tokens.toList.take offset := by
  simp only [List.drop_zero]
  have hlen : tokens.toList.length = tokens.size := (Seq.size_eq tokens).symm
  by_cases h : offset ≤ tokens.size
  · rw [Nat.min_eq_left h]
  · have h' : tokens.size ≤ offset := Nat.le_of_lt (Nat.lt_of_not_le h)
    rw [Nat.min_eq_right h',
        List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)]

-- Helper: suf = tokens.toList.drop (offset + count) (clamped)
private theorem splice_suf_eq (tokens : KTokens τ) (offset count : Nat) :
    let sz  := tokens.size
    let off := min offset sz
    let lim := min (off + count) sz
    (tokens.toList.drop lim).take (sz - lim) = tokens.toList.drop (offset + count) := by
  simp only
  have hlen : tokens.toList.length = tokens.size := (Seq.size_eq tokens).symm
  -- Step 1: (drop lim).take (sz - lim) = drop lim (remaining length is exactly sz - lim).
  rw [List.take_of_length_le (by simp [List.length_drop, hlen])]
  -- Step 2: now goal is drop lim = drop (offset + count); case-split on offset + count vs sz.
  by_cases h : offset + count ≤ tokens.size
  · -- offset + count ≤ sz: min disappears, lim = offset + count.
    have hoff : min offset tokens.size = offset := Nat.min_eq_left (by omega)
    rw [hoff, Nat.min_eq_left h]
  · -- offset + count > sz: both sides are [].
    have hge : tokens.size ≤ offset + count := Nat.le_of_lt (Nat.lt_of_not_le h)
    -- lim = tokens.size (the min caps at sz).
    have hlim_eq : min (min offset tokens.size + count) tokens.size = tokens.size := by
      apply Nat.min_eq_right
      by_cases ho : offset ≤ tokens.size
      · rw [Nat.min_eq_left ho]; omega
      · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le ho))]; omega
    rw [hlim_eq, List.drop_eq_nil_of_le (by omega)]
    exact (List.drop_eq_nil_of_le (by omega)).symm

theorem toList_splice (tokens : KTokens τ) (offset count : Nat) (replacement : KTokens τ) :
    (KTokens.splice tokens offset count replacement).toList =
      tokens.toList.take offset ++ replacement.toList ++ tokens.toList.drop (offset + count) := by
  simp only [KTokens.splice, ktokens_toList_ofList]
  simp only [List.append_assoc]
  rw [window_eq, window_eq]
  rw [splice_pre_eq, splice_suf_eq]

end Silmaril.Proofs.Prelude.Tokens
