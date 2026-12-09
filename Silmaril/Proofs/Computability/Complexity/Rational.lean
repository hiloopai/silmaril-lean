module

public import Silmaril.Computability.Complexity.Rational.Defs

/-! Proofs for `Silmaril.Computability.Complexity.Rational.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Computability.Complexity.Rational

open Silmaril.Computability.Complexity.ClassSet

theorem lowerCut_strictMono : StrictMono lowerCut := by
  intro x y lt
  refine ⟨fun q (hq : (q : ℝ) < x) => (hq.trans lt : (q : ℝ) < y), fun sub => ?_⟩
  obtain ⟨q, xq, qy⟩ := exists_rat_btwn lt
  exact absurd (sub qy) (not_lt.2 xq.le)

theorem lowerCut_subset_iff {x y : ℝ} : lowerCut x ⊆ lowerCut y ↔ x ≤ y := by
  refine ⟨fun sub => not_lt.1 fun lt => ?_, fun le q (hq : (q : ℝ) < x) => (hq.trans_le le : _)⟩
  obtain ⟨q, yq, qx⟩ := exists_rat_btwn lt
  exact absurd (sub qx) (not_lt.2 yq.le)

theorem pull_subset_of_translate {α : Type*} {K : Class} {d₁ d₂ : Nat → α} {t : Nat → Nat}
    (translate : ∀ m, d₂ (t m) = d₁ m) (closed : PreimageClosed K t) :
    pull d₂ K ⊆ pull d₁ K := by
  intro S member
  have : d₁ ⁻¹' S = t ⁻¹' (d₂ ⁻¹' S) := by ext m; simp [translate]
  change d₁ ⁻¹' S ∈ K
  exact this ▸ closed _ member

theorem natToRat_mem_pull {K : Class} {decode : Nat → ℚ} (e : NatEmbedding decode)
    (closed : RetractClosed K e.range e.retract) {L : NatSet} (member : L ∈ K) :
    natToRat L ∈ pull decode K := by
  have : decode ⁻¹' natToRat L = {m | m ∈ e.range ∧ e.retract m ∈ L} := by
    ext m
    simp only [natToRat, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, nL, eq⟩
      have range : m ∈ e.range := (e.mem_range m).2 ⟨n, eq.symm⟩
      refine ⟨range, ?_⟩
      have := e.decode_of_mem_range m range
      rw [← eq] at this
      exact (Nat.cast_injective this : n = e.retract m) ▸ nL
    · rintro ⟨range, rL⟩
      exact ⟨_, rL, (e.decode_of_mem_range m range).symm⟩
  change decode ⁻¹' natToRat L ∈ K
  exact this ▸ closed L member

theorem mem_of_natToRat_mem_pull {K : Class} {decode : Nat → ℚ} (e : NatEmbedding decode)
    (closed : PreimageClosed K e.code) {L : NatSet} (member : natToRat L ∈ pull decode K) :
    L ∈ K := by
  have : e.code ⁻¹' (decode ⁻¹' natToRat L) = L := by
    ext n
    simp [natToRat, e.decode_code]
  exact this ▸ closed _ member

theorem decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z := by
  cases z with
  | ofNat n => simp [decodeInt, encodeInt]
  | negSucc n =>
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [decodeInt, encodeInt, h1, h2, Int.negSucc_eq]
    omega

theorem decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := by
  have den : ((q.den - 1 : Nat) : ℚ) + 1 = q.den := by
    rw [Nat.cast_sub q.den_pos, Nat.cast_one, sub_add_cancel]
  simp only [decodeRat, encodeRat, Nat.unpair_pair, decodeInt_encodeInt, den]
  exact Rat.num_div_den q

theorem decodeRat_natCode (n : Nat) : decodeRat (natCode n) = n := by
  simp [decodeRat, natCode, decodeInt]

theorem decodeRat_of_mem_natRange (m : Nat) (h : m ∈ natRange) : decodeRat m = natRetract m := by
  obtain ⟨even, c, hc⟩ := h
  have pos : ((m.unpair.2 : ℚ) + 1) ≠ 0 := by positivity
  simp only [decodeRat, decodeInt, natRetract, even, ite_true, hc]
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  push_cast
  field_simp

theorem mem_natRange (m : Nat) : m ∈ natRange ↔ ∃ n : Nat, decodeRat m = n := by
  have pos : ((m.unpair.2 : ℚ) + 1) ≠ 0 := by positivity
  constructor
  · intro h
    exact ⟨natRetract m, decodeRat_of_mem_natRange m h⟩
  · rintro ⟨n, hn⟩
    rw [decodeRat, div_eq_iff pos] at hn
    have hz : decodeInt m.unpair.1 = (n * (m.unpair.2 + 1) : Nat) := by exact_mod_cast hn
    unfold decodeInt at hz
    split_ifs at hz with even
    · refine ⟨even, n, ?_⟩
      have : m.unpair.1 / 2 = n * (m.unpair.2 + 1) := by exact_mod_cast hz
      rw [this, Nat.mul_comm]
    · omega

end Silmaril.Proofs.Computability.Complexity.Rational
