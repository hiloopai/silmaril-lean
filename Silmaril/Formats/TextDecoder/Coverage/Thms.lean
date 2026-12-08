module

public import Silmaril.Formats.TextDecoder.Coverage.Defs
import Silmaril.Proofs.Formats.TextDecoder.Coverage

/-!
# Coverage laws

* `codes d ⊆ scalarValues`, and membership is decided through `Char.ofNat`
  (`mem_codes_iff`); coverage of a character is coverage of its code point.
* `CoversCodeRange d lo hi ↔ Set.Icc lo hi ∩ scalarValues ⊆ codes d`: a code
  range is covered when every scalar value in it is (surrogates are skipped).
* `CoversAllChars d ↔ codes d = scalarValues`.
* Coverage grows along graph extension (`codes_mono`).
* Density: `DenseBelow S N ↔ (0 < N → 0 ∈ S) ∧ DenseBelowExceptZero S N`;
  a missing point below `N` refutes `DenseBelow S N`; a closed interval or an
  initial segment yields a run.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

variable {σ : Type}

theorem toNat_mem_scalarValues (c : Char) : c.toNat ∈ scalarValues :=
  Proofs.Formats.TextDecoder.toNat_mem_scalarValues c

theorem toNat_ofNat_of_mem {n : ℕ} (h : n ∈ scalarValues) : (Char.ofNat n).toNat = n :=
  Proofs.Formats.TextDecoder.toNat_ofNat_of_mem h

theorem codes_subset_scalarValues (d : σ → Option Char) : codes d ⊆ scalarValues :=
  Proofs.Formats.TextDecoder.codes_subset_scalarValues d

theorem mem_codes_iff {d : σ → Option Char} {n : ℕ} :
    n ∈ codes d ↔ n ∈ scalarValues ∧ Char.ofNat n ∈ covered d :=
  Proofs.Formats.TextDecoder.mem_codes_iff

theorem char_mem_covered_iff {d : σ → Option Char} {c : Char} :
    c ∈ covered d ↔ c.toNat ∈ codes d :=
  Proofs.Formats.TextDecoder.char_mem_covered_iff

theorem codes_mono {d e : σ → Option Char} (h : Extends d e) : codes d ⊆ codes e :=
  Proofs.Formats.TextDecoder.codes_mono h

theorem coversNul_iff {d : σ → Option Char} : CoversNul d ↔ 0 ∈ codes d :=
  Proofs.Formats.TextDecoder.coversNul_iff

theorem coversCodeRange_iff {d : σ → Option Char} {lo hi : ℕ} :
    CoversCodeRange d lo hi ↔ Set.Icc lo hi ∩ scalarValues ⊆ codes d :=
  Proofs.Formats.TextDecoder.coversCodeRange_iff

theorem coversAllChars_iff_codes {d : σ → Option Char} :
    CoversAllChars d ↔ codes d = scalarValues :=
  Proofs.Formats.TextDecoder.coversAllChars_iff_codes

theorem coversText_append {d : σ → Option Char} {s t : String} :
    CoversText d (s ++ t) ↔ CoversText d s ∧ CoversText d t :=
  Proofs.Formats.TextDecoder.coversText_append

theorem denseBelow_iff {S : Set ℕ} {N : ℕ} :
    DenseBelow S N ↔ (0 < N → 0 ∈ S) ∧ DenseBelowExceptZero S N :=
  Proofs.Formats.TextDecoder.denseBelow_iff

theorem not_denseBelow {S : Set ℕ} {N n : ℕ} (hn : n ∉ S) (hlt : n < N) : ¬ DenseBelow S N :=
  fun h => hn (h hlt)

theorem denseBelow_mono {S T : Set ℕ} {N M : ℕ} (hST : S ⊆ T) (hMN : M ≤ N)
    (h : DenseBelow S N) : DenseBelow T M :=
  Proofs.Formats.TextDecoder.denseBelow_mono hST hMN h

theorem hasRun_of_denseOnIcc {S : Set ℕ} {lo hi : ℕ} (h : DenseOnIcc S lo hi) :
    HasRun S (hi + 1 - lo) :=
  Proofs.Formats.TextDecoder.hasRun_of_denseOnIcc h

theorem hasRun_of_denseBelow {S : Set ℕ} {N : ℕ} (h : DenseBelow S N) : HasRun S N :=
  Proofs.Formats.TextDecoder.hasRun_of_denseBelow h

end Silmaril.Formats.TextDecoder
