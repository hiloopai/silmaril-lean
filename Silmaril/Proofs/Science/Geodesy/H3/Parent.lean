module

public import Silmaril.Science.Geodesy.H3.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Science.Geodesy.H3

open Silmaril.Science.Geodesy.H3

private theorem header_atResolution (word : Index) (target : BitVec 4) :
    (word.atResolution target).header = word.header := by
  simp only [Index.header, Index.atResolution, BitVec.extractLsb'_append_eq_left]

theorem resolution_atResolution (word : Index) (target : BitVec 4) :
    (word.atResolution target).resolution = target := by
  unfold Index.resolution Index.atResolution
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 52 + 4 ≤ 56)]
  exact BitVec.extractLsb'_append_eq_left

theorem baseCell_atResolution (word : Index) (target : BitVec 4) :
    (word.atResolution target).baseCell = word.baseCell := by
  unfold Index.baseCell Index.atResolution
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 45 + 7 ≤ 56),
    BitVec.extractLsb'_append_eq_of_add_le (by decide : 45 + 7 ≤ 52)]
  exact BitVec.extractLsb'_append_eq_left

private theorem digits_atResolution (word : Index) (target : BitVec 4) :
    (word.atResolution target).digits =
      word.digits ||| (BitVec.allOnes (3 * (15 - target.toNat))).setWidth 45 := by
  unfold Index.digits Index.atResolution
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 45 ≤ 56),
    BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 45 ≤ 52)]
  exact BitVec.extractLsb'_append_eq_right

theorem digit_atResolution (word : Index) (target : BitVec 4) (i : Fin 15) :
    (word.atResolution target).digit i =
      if i.val < target.toNat then word.digit i else 7 := by
  unfold Index.digit
  rw [digits_atResolution]
  by_cases hi : i.val < target.toNat
  · rw [ite_eq_left hi]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hmask : ¬ 3 * (14 - i.val) + j < 3 * (15 - target.toNat) := by omega
    simp [hj, hmask]
  · rw [ite_eq_right hi]
    change _ = BitVec.allOnes 3
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hiRange := i.isLt
    have hlane : 3 * (14 - i.val) + j < 45 := by omega
    have hmask : 3 * (14 - i.val) + j < 3 * (15 - target.toNat) := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_allOnes, hj, hlane, hmask, decide_true, Bool.true_and, Bool.or_true]

private theorem eq_of_fields {a b : Index} (hh : a.header = b.header)
    (hr : a.resolution = b.resolution) (hb : a.baseCell = b.baseCell)
    (hd : ∀ i : Fin 15, a.digit i = b.digit i) : a = b := by
  have hDigits : a.digits = b.digits := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    let i : Fin 15 := ⟨14 - k / 3, by omega⟩
    have hLane : 3 * (14 - i.val) + k % 3 = k := by
      dsimp [i]
      omega
    have hBit := congrArg (fun d : BitVec 3 => d.getLsbD (k % 3)) (hd i)
    simpa only [Index.digit, BitVec.getLsbD_extractLsb', Nat.mod_lt k (by decide : 0 < 3),
      decide_true, Bool.true_and, hLane] using hBit
  have pack (word : Index) :
      word.header ++ (word.resolution ++ (word.baseCell ++ word.digits)) = word := by
    unfold Index.header Index.resolution Index.baseCell Index.digits
    rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 45 = 0 + 45),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 52 = 0 + 52),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 0 + 56)]
    exact BitVec.extractLsb'_eq_self
  rw [← pack a, ← pack b, hh, hr, hb, hDigits]

theorem atResolution_self {word : Index} (hw : word.Valid) :
    word.atResolution word.resolution = word := by
  obtain ⟨_, _, _, _, hd, _⟩ := hw
  refine eq_of_fields (header_atResolution _ _) (resolution_atResolution _ _)
    (baseCell_atResolution _ _) ?_
  intro i
  by_cases hi : i.val < word.resolution.toNat
  · simp [digit_atResolution, hi]
  · simpa [digit_atResolution, hi] using (show word.digit i = 7 by simpa [hi] using hd i).symm

theorem atResolution_atResolution (word : Index) {middle target : BitVec 4}
    (ht : target.toNat ≤ middle.toNat) :
    (word.atResolution middle).atResolution target = word.atResolution target := by
  apply eq_of_fields
  · simp only [header_atResolution]
  · simp only [resolution_atResolution]
  · simp only [baseCell_atResolution]
  · intro i
    by_cases hi : i.val < target.toNat
    · simp [digit_atResolution, hi, Nat.lt_of_lt_of_le hi ht]
    · simp [digit_atResolution, hi]

theorem valid_atResolution {word : Index} (hw : word.Valid) {target : BitVec 4}
    (ht : target.toNat ≤ word.resolution.toNat) : (word.atResolution target).Valid := by
  rw [Index.Valid]
  simp only [Index.highBit, Index.mode, Index.reserved, header_atResolution,
    baseCell_atResolution, resolution_atResolution]
  obtain ⟨hh, hm, hr, hb, hd, hp⟩ := hw
  refine ⟨hh, hm, hr, hb, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < target.toNat
    · have hiChild := Nat.lt_of_lt_of_le hi ht
      simpa [digit_atResolution, hi, hiChild] using hd i
    · simp [digit_atResolution, hi]
  · intro hbase i hi hOne
    have hiChild := Nat.lt_of_lt_of_le hi ht
    rw [digit_atResolution, ite_eq_left hi] at hOne
    obtain ⟨j, hj, hNonzero⟩ := hp hbase i hiChild hOne
    exact ⟨j, hj, by rwa [digit_atResolution, ite_eq_left (Nat.lt_trans hj hi)]⟩

theorem cellToParent_eq_ok {word : Index} (hw : word.Valid) {target : Int}
    (h₀ : 0 ≤ target) (ht : target.toNat ≤ word.resolution.toNat) :
    cellToParent word target = .ok (word.atResolution (BitVec.ofNat 4 target.toNat)) := by
  have hRes := word.resolution.isLt
  have hRange : ¬ (target < 0 ∨ 15 < target) := by omega
  simp [cellToParent, isValidCell, hw, hRange, Nat.not_lt.mpr ht]

theorem cellToParent_spec {word parent : Index} {target : Int}
    (h : cellToParent word target = .ok parent) :
    word.Valid ∧ parent.Valid ∧ parent.resolution.toNat = target.toNat ∧
      parent.baseCell = word.baseCell ∧
      ∀ i : Fin 15, parent.digit i = if i.val < target.toNat then word.digit i else 7 := by
  unfold cellToParent at h
  split at h
  · contradiction
  next hValid =>
    have hw : word.Valid := by simpa [isValidCell] using hValid
    split at h
    · contradiction
    split at h
    · contradiction
    next hMismatch =>
      cases h
      have ht := Nat.le_of_not_gt hMismatch
      have hRes := word.resolution.isLt
      have hFits : (BitVec.ofNat 4 target.toNat).toNat = target.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ht hRes)]
      refine ⟨hw, valid_atResolution hw (by rwa [hFits]), ?_, baseCell_atResolution _ _, ?_⟩
      · rw [resolution_atResolution, hFits]
      · intro i
        rw [digit_atResolution, hFits]

end Silmaril.Proofs.Science.Geodesy.H3
