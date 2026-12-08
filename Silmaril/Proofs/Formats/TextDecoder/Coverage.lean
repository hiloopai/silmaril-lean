module

public import Silmaril.Formats.TextDecoder.Coverage.Defs
public import Silmaril.Encoding.Unicode
public import Mathlib.Order.Interval.Set.Basic

/-! Proofs for `Silmaril.Formats.TextDecoder.Coverage.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.TextDecoder

open Silmaril.Formats.TextDecoder

variable {σ : Type}

theorem toNat_mem_scalarValues (c : Char) : c.toNat ∈ scalarValues :=
  Unicode.charToNat_valid c

theorem toNat_ofNat_of_mem {n : ℕ} (h : n ∈ scalarValues) : (Char.ofNat n).toNat = n :=
  Unicode.charToNat_ofNat h

theorem codes_subset_scalarValues (d : σ → Option Char) : codes d ⊆ scalarValues := by
  rintro _ ⟨c, -, rfl⟩
  exact toNat_mem_scalarValues c

theorem mem_codes_iff {d : σ → Option Char} {n : ℕ} :
    n ∈ codes d ↔ n ∈ scalarValues ∧ Char.ofNat n ∈ covered d := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨toNat_mem_scalarValues c, by rw [Char.ofNat_toNat]; exact hc⟩
  · rintro ⟨hn, hc⟩
    exact ⟨_, hc, toNat_ofNat_of_mem hn⟩

theorem char_mem_covered_iff {d : σ → Option Char} {c : Char} :
    c ∈ covered d ↔ c.toNat ∈ codes d := by
  constructor
  · intro h
    exact ⟨c, h, rfl⟩
  · rintro ⟨c', hc', h⟩
    rwa [← Char.toNat_inj.mp h]

theorem codes_mono {d e : σ → Option Char} (h : Extends d e) : codes d ⊆ codes e := by
  rintro _ ⟨c, ⟨s, hs⟩, rfl⟩
  exact ⟨c, ⟨s, h s c hs⟩, rfl⟩

theorem coversNul_iff {d : σ → Option Char} : CoversNul d ↔ 0 ∈ codes d := by
  rw [mem_codes_iff]
  exact ⟨fun h => ⟨Or.inl (by decide), h⟩, fun h => h.2⟩

theorem coversCodeRange_iff {d : σ → Option Char} {lo hi : ℕ} :
    CoversCodeRange d lo hi ↔ Set.Icc lo hi ∩ scalarValues ⊆ codes d := by
  constructor
  · rintro h n ⟨hn, hv⟩
    refine mem_codes_iff.mpr ⟨hv, h _ ?_⟩
    rw [toNat_ofNat_of_mem hv]
    exact hn
  · intro h c hc
    exact char_mem_covered_iff.mpr (h ⟨hc, toNat_mem_scalarValues c⟩)

theorem coversAllChars_iff_codes {d : σ → Option Char} :
    CoversAllChars d ↔ codes d = scalarValues := by
  constructor
  · intro h
    refine Set.Subset.antisymm (codes_subset_scalarValues d) fun n hn => ?_
    exact mem_codes_iff.mpr ⟨hn, h _⟩
  · intro h c
    apply char_mem_covered_iff.mpr
    rw [h]
    exact toNat_mem_scalarValues c

theorem coversText_append {d : σ → Option Char} {s t : String} :
    CoversText d (s ++ t) ↔ CoversText d s ∧ CoversText d t := by
  simp only [CoversText, String.toList_append, List.mem_append]
  constructor
  · intro h
    exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨hs, ht⟩ c (hc | hc)
    · exact hs c hc
    · exact ht c hc

theorem denseBelow_iff {S : Set ℕ} {N : ℕ} :
    DenseBelow S N ↔ (0 < N → 0 ∈ S) ∧ DenseBelowExceptZero S N := by
  constructor
  · intro h
    exact ⟨fun hN => h (Set.mem_Iio.mpr hN), fun n hn => h (Set.mem_Iio.mpr hn.2)⟩
  · rintro ⟨h0, h⟩ n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact h0 hn
    · exact h ⟨hpos, hn⟩

theorem not_denseBelow {S : Set ℕ} {N n : ℕ} (hn : n ∉ S) (hlt : n < N) : ¬ DenseBelow S N :=
  fun h => hn (h hlt)

theorem denseBelow_mono {S T : Set ℕ} {N M : ℕ} (hST : S ⊆ T) (hMN : M ≤ N)
    (h : DenseBelow S N) : DenseBelow T M :=
  fun _ hn => hST (h (lt_of_lt_of_le hn hMN))

theorem hasRun_of_denseOnIcc {S : Set ℕ} {lo hi : ℕ} (h : DenseOnIcc S lo hi) :
    HasRun S (hi + 1 - lo) := by
  refine ⟨lo, fun n hn => h ⟨hn.1, ?_⟩⟩
  have := hn.1
  have := hn.2
  omega

theorem hasRun_of_denseBelow {S : Set ℕ} {N : ℕ} (h : DenseBelow S N) : HasRun S N :=
  ⟨0, fun n hn => h (by simpa using hn.2)⟩

end Silmaril.Proofs.Formats.TextDecoder
