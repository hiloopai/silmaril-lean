module

public import Silmaril.Computability.FiniteSpectrum.Verifier.Defs
import Mathlib.Data.Nat.Digits.Lemmas

public section

namespace Silmaril.Computability.FiniteSpectrum.Verifier.Proofs

open CertificateBounds

private theorem parseTail_value (bits : List Bool) (acc : Nat) :
    (parseTail bits acc).value =
      Nat.ofDigits 2 ((bits.reverse.map Bool.toNat) ++ [acc]) := by
  induction bits generalizing acc with
  | nil => simp [parseTail]
  | cons bit bits ih =>
    rw [parseTail, Run.charge, List.reverse_cons, List.map_append, List.append_assoc, ih]
    rw [Nat.ofDigits_append (l2 := [2 * acc + bit.toNat]), Nat.ofDigits_append (l2 :=
      [bit].map Bool.toNat ++ [acc])]
    simp [Nat.ofDigits, Nat.mul_comm 2 acc, Nat.add_comm]

theorem parseSize_value (input : List Bool) : (parseSize input).value = decodeSize input := by
  cases input with
  | nil => rfl
  | cons bit rest =>
    cases bit with
    | false => rfl
    | true => simp [parseSize, Run.bind, decodeSize, parseTail_value, Bool.toNat]

private theorem parseTail_steps (bits : List Bool) (acc : Nat) :
    (parseTail bits acc).steps = 8 * (bits.length + 1) := by
  induction bits generalizing acc with
  | nil => rfl
  | cons bit bits ih => simp only [parseTail, Run.charge, ih, List.length_cons]; omega

theorem parseSize_steps (input : List Bool) : (parseSize input).steps ≤ 8 * (input.length + 1) := by
  cases input with
  | nil => decide
  | cons bit rest =>
    cases bit <;> simp only [parseSize, Run.bind, parseTail_steps, List.length_cons] <;> omega

private theorem parseTail_peak (bits : List Bool) (acc : Nat) :
    acc ≤ (parseTail bits acc).value ∧
    (parseTail bits acc).peak ≤ max 2 (parseTail bits acc).value := by
  induction bits generalizing acc with
  | nil => simp [parseTail]
  | cons bit bits ih =>
    have h := ih (2 * acc + bit.toNat)
    simp only [parseTail, Run.charge]
    exact ⟨(show acc ≤ 2 * acc + bit.toNat by omega).trans h.1,
      max_le (max_le (le_max_left _ _) ((show acc ≤ 2 * acc + bit.toNat by omega).trans
        (h.1.trans (le_max_right _ _)))) h.2⟩

theorem parseSize_peak (input : List Bool) :
    (parseSize input).peak ≤ max 2 ((decodeSize input).getD 0) := by
  cases input with
  | nil => decide
  | cons bit rest =>
    cases bit with
    | false => change 1 ≤ 2; decide
    | true =>
      rw [← parseSize_value]
      change max (parseTail rest 1).peak 1 ≤ max 2 (parseTail rest 1).value
      exact max_le (parseTail_peak rest 1).2 ((by decide : 1 ≤ 2).trans (le_max_left _ _))

theorem exactLength_value (n : Nat) (bits : List Bool) :
    (exactLength n bits).value = (bits.length == n) := by
  induction n generalizing bits with
  | zero => cases bits <;> rfl
  | succ n ih => cases bits <;> simp [exactLength, Run.charge, ih]

theorem exactLength_resource (n : Nat) (bits : List Bool) :
    (exactLength n bits).steps ≤ 8 * (n + 1) ∧ (exactLength n bits).peak ≤ n := by
  induction n generalizing bits with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    cases bits with
    | nil => exact ⟨by change 8 ≤ 8 * (n + 1 + 1); omega, Nat.le_refl _⟩
    | cons bit bits =>
      obtain ⟨hs, hp⟩ := ih bits
      exact ⟨by change 8 + (exactLength n bits).steps ≤ 8 * (n + 1 + 1); omega,
        max_le (Nat.le_refl _) (hp.trans (Nat.le_succ n))⟩

theorem scanBit_value (i : Nat) (bits : List Bool) (h : i < bits.length) :
    (scanBit i bits).value = bits[i] := by
  induction i generalizing bits with
  | zero => cases bits with
    | nil => simp at h
    | cons => rfl
  | succ i ih =>
    cases bits with
    | nil => simp at h
    | cons bit bits => exact ih bits (by simpa using h)

theorem scanBit_resource (i : Nat) (bits : List Bool) :
    (scanBit i bits).steps ≤ 8 * (i + 1) ∧ (scanBit i bits).peak ≤ i := by
  induction i generalizing bits with
  | zero => cases bits <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ i ih =>
    cases bits with
    | nil => exact ⟨by change 8 ≤ 8 * (i + 1 + 1); omega, Nat.le_refl _⟩
    | cons bit bits =>
      obtain ⟨hs, hp⟩ := ih bits
      exact ⟨by change 8 + (scanBit i bits).steps ≤ 8 * (i + 1 + 1); omega,
        max_le (Nat.le_refl _) (hp.trans (Nat.le_succ i))⟩

end Silmaril.Computability.FiniteSpectrum.Verifier.Proofs
