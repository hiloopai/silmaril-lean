module

public import Silmaril.Numeric.Approx.Spacing.Defs
import Silmaril.Numeric.Unum.TypeIII.Thms
import Silmaril.Proofs.Numeric.Approx.Spacing.Grid

public section

namespace Silmaril.Proofs.Numeric.Approx.Spacing

open Silmaril.Numeric.Approx.Spacing Silmaril.Numeric.Unum.TypeIII

variable {n : ℕ}

theorem posit_read (p : Posit n) : read? p = p.decode.map Dyadic.toRat := by
  change read? p.asGeneral = _
  unfold Posit.asGeneral
  cases p.decode <;> rfl

theorem finite_indices (p : Posit n) :
    p.bits.toInt ∈ Set.Icc (-positMax n) (positMax n) ↔ p.decode ≠ none := by
  have h := p.valid
  have lb := BitVec.toInt_intMin_le p.bits
  have ub := BitVec.toInt_le (x := p.bits)
  have hm := BitVec.toInt_intMin_of_pos (v := n) (by omega)
  have ne : p = Posit.nar p.valid ↔ p.bits.toInt = (BitVec.intMin n).toInt := by
    rw [BitVec.toInt_inj]
    cases p
    simp [Posit.nar, ← BitVec.toNat_inj, BitVec.toNat_intMin]
  rw [ne_eq, Posit.decode_none, ne, Set.mem_Icc]
  unfold positMax
  omega

theorem posit_lawful (n : ℕ) : Lawful (read? (α := Posit n)) := by
  intro p
  let b := positMax n
  let v := positValue p.valid
  let word (i : ℤ) : Posit n := ⟨BitVec.ofInt n i, p.valid⟩
  have hn := p.valid
  have size : -b < b := by
    have h : (1 : ℤ) < 2 ^ (n - 1) := one_lt_pow₀ (by decide) (by omega)
    unfold b positMax
    omega
  have idx (i : ℤ) (hi : i ∈ Set.Icc (-b) b) : (word i).bits.toInt = i := by
    simp only [Set.mem_Icc, b, positMax] at hi
    exact BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)
  have decoded (i : ℤ) (hi : i ∈ Set.Icc (-b) b) :
      ∃ d, (word i).decode = some d ∧ v i = d.toRat := by
    have a := (finite_indices (word i)).mp (by rw [idx i hi]; exact hi)
    cases he : (word i).decode with
    | none => contradiction
    | some d =>
      refine ⟨d, rfl, ?_⟩
      change (read? (word i)).getD 0 = _
      rw [posit_read, he]
      rfl
  have mon : StrictMonoOn v (Set.Icc (-b) b) := by
    intro i hi j hj hlt
    obtain ⟨x, hx, ex⟩ := decoded i hi
    obtain ⟨y, hy, ey⟩ := decoded j hj
    rw [ex, ey, ← compare_lt_iff_lt, ← Posit.nativeCompare_finite hx hy,
      Posit.nativeCompare, Int.compare_eq_lt, idx i hi, idx j hj]
    exact hlt
  have coords (a : Posit n) (x : ℚ) (hx : read? a = some x) :
      a.bits.toInt ∈ Set.Icc (-b) b ∧ v a.bits.toInt = x := by
    have ha : a.decode ≠ none := by intro h; simp [posit_read, h] at hx
    refine ⟨(finite_indices a).mpr ha, ?_⟩
    change (read? (word a.bits.toInt)).getD 0 = _
    have eq : word a.bits.toInt = a := by simp [word]
    rw [eq, hx]
    rfl
  have image : Image (read? (α := Posit n)) = (· ∈ v '' Set.Icc (-b) b) := by
    funext x
    apply propext
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.bits.toInt, coords a x ha⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨d, hd, he⟩ := decoded i hi
      exact ⟨word i, by simp [posit_read, hd, he]⟩
  have eq : sample? p = (read? p).map fun _ => indexed (-b) b v p.bits.toInt := rfl
  rw [eq, image]
  cases h : read? p with
  | none => simp
  | some x =>
    obtain ⟨hi, hv⟩ := coords p x h
    refine ⟨congrArg some hv, ?_⟩
    intro s hs
    rw [← Option.some.inj hs]
    exact indexed_correct size mon hi

end Silmaril.Proofs.Numeric.Approx.Spacing
