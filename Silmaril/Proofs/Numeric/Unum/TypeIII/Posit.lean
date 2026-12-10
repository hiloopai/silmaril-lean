module

public import Silmaril.Numeric.Unum.TypeIII.Defs
import Silmaril.Proofs.Numeric.Unum.TypeIII.Fields
import Silmaril.Proofs.Numeric.Unum.TypeIII.Value

/-! Relate the original word, exceptional encodings and decoded values. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeIII

open Silmaril.Numeric.Unum.TypeIII

variable {n : Nat}

private theorem bits_inj {p q : Posit n} (h : p.bits = q.bits) : p = q := by
  cases p; cases q; cases h; rfl

theorem ofNat?_eq_some (u : Nat) (p : Posit n) :
    Posit.ofNat? n u = some p ↔ p.bits.toNat = u := by
  unfold Posit.ofNat?
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact Nat.mod_eq_of_lt h.2
    · intro he
      apply bits_inj
      exact BitVec.toNat_inj.mp ((Nat.mod_eq_of_lt h.2).trans he.symm)
  · have := p.bits.isLt
    have := p.valid
    simp; omega

private theorem radix (h : 2 ≤ n) : 2 ^ n = 2 ^ (n - 1) * 2 := by
  rw [← Nat.pow_succ, show (n - 1).succ = n by omega]

theorem payload_lt (p : Posit n) : p.payload < 2 ^ (n - 1) := by
  have h := p.bits.isLt
  rw [radix p.valid] at h
  simp only [Posit.payload, Posit.signBit, decide_eq_true_eq]
  split <;> omega

private theorem signed_eq (p : Posit n) :
    p.bits.toInt = (p.payload : Int) - (if p.signBit then (2 ^ (n - 1) : Nat) else 0) := by
  rw [BitVec.toInt_eq_toNat_cond, radix p.valid]
  simp only [Posit.payload, Posit.signBit, decide_eq_true_eq]
  split <;> split <;> omega

theorem fields_bounds (p : Posit n) :
    1 ≤ p.fields.runLength ∧ p.fields.runLength ≤ n - 1 ∧
      p.fields.fractionBits = n - (p.fields.runLength + 4) ∧ p.fields.exponent < 4 := by
  have := p.valid
  have hp := payload_lt p
  rw [show n - 1 = n - 2 + 1 by omega] at hp
  obtain ⟨hr, hm, hs⟩ := read_bounds _ _ hp
  change p.fields.runLength ≤ _ at hr
  change p.fields.suffixBits = n - 2 - p.fields.runLength at hm
  refine ⟨?_, by omega, by unfold Fields.fractionBits; omega, exponent_lt_four _ hs⟩
  unfold Fields.runLength
  split <;> omega

theorem nar_bits (h : 2 ≤ n) : (Posit.nar h).bits.toNat = 2 ^ (n - 1) := by
  apply Nat.mod_eq_of_lt
  rw [radix h]
  have := Nat.two_pow_pos (n - 1)
  omega

theorem decode_none (p : Posit n) : p.decode = none ↔ p = Posit.nar p.valid := by
  have he : p = Posit.nar p.valid ↔ p.bits.toNat = 2 ^ (n - 1) :=
    ⟨fun h => (congrArg (fun q : Posit n => q.bits.toNat) h).trans (nar_bits _),
      fun h => bits_inj (BitVec.toNat_inj.mp (h.trans (nar_bits _).symm))⟩
  rw [he]
  simp only [Posit.decode, Posit.payload, Posit.signBit, decide_eq_true_eq]
  by_cases h : 2 ^ (n - 1) ≤ p.bits.toNat
  · simp [h]; omega
  · simp [h]; split <;> simp <;> omega

theorem signBit_iff {p : Posit n} {x : Dyadic} (h : p.decode = some x) :
    p.signBit = true ↔ x.toRat < 0 := by
  unfold Posit.decode at h
  cases hs : p.signBit <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
  · split at h <;> cases h
    · simp
    · simp [(value_pos p.fields).le]
  · split at h <;> cases h
    simp [value_neg p.fields]

theorem nativeCompare_eq (p q : Posit n) : p.nativeCompare q = .eq ↔ p = q := by
  rw [Posit.nativeCompare, Int.compare_eq_eq]
  exact ⟨fun h => bits_inj (BitVec.eq_of_toInt_eq h), fun h => by rw [h]⟩

theorem nativeCompare_nar (p : Posit n) (h : p ≠ Posit.nar p.valid) :
    (Posit.nar p.valid).nativeCompare p = .lt := by
  have he : p.bits.toNat ≠ 2 ^ (n - 1) :=
    fun eq => h (bits_inj (BitVec.toNat_inj.mp (eq.trans (nar_bits _).symm)))
  rw [Posit.nativeCompare, Int.compare_eq_lt, signed_eq, signed_eq]
  simp only [Posit.payload, Posit.signBit, nar_bits, decide_eq_true_eq,
    le_refl, ↓reduceIte, Nat.sub_self]
  have := Nat.two_pow_pos (n - 1)
  split <;> omega

private theorem finite_lt {p q : Posit n} {x y : Dyadic}
    (hp : p.decode = some x) (hq : q.decode = some y) (hlt : p.bits.toInt < q.bits.toInt) :
    x.toRat < y.toRat := by
  have nvalid := p.valid
  have hu := payload_lt p
  have hv := payload_lt q
  have hv' : q.payload < 2 ^ (n - 2 + 1) := by
    rwa [show n - 2 + 1 = n - 1 by omega]
  rw [signed_eq, signed_eq] at hlt
  simp only [Posit.decode] at hp hq
  cases sp : p.signBit <;> cases sq : q.signBit <;>
    simp only [sp, sq, Bool.false_eq_true, ↓reduceIte] at hlt hp hq
  · have h : p.payload < q.payload := by omega
    rw [ite_eq_right (by omega : q.payload ≠ 0), Option.some.injEq] at hq
    subst y
    split at hp <;> cases hp
    · rw [Dyadic.toRat_zero]; exact value_pos _
    · exact value_order false _ _ _ h hv'
  · omega
  · split at hp <;> cases hp
    split at hq <;> cases hq
    · rw [Dyadic.toRat_zero]; exact value_neg _
    · exact (value_neg _).trans (value_pos _)
  · split at hp <;> cases hp
    split at hq <;> cases hq
    exact value_order true _ _ _ (by omega) hv'

theorem nativeCompare_finite {p q : Posit n} {x y : Dyadic}
    (hp : p.decode = some x) (hq : q.decode = some y) :
    p.nativeCompare q = compare x.toRat y.toRat := by
  cases hc : p.nativeCompare q
  · exact (compare_lt_iff_lt.mpr (finite_lt hp hq (Int.compare_eq_lt.mp hc))).symm
  · have := (nativeCompare_eq p q).1 hc
    subst q
    have := Option.some.inj (hp.symm.trans hq)
    subst y
    exact (compare_eq_iff_eq.mpr rfl).symm
  · exact (compare_gt_iff_gt.mpr (finite_lt hq hp (Int.compare_eq_gt.mp hc))).symm

theorem decode_injective : Function.Injective (Posit.decode (n := n)) := by
  intro p q h
  cases hp : p.decode with
  | none => exact ((decode_none p).1 hp).trans ((decode_none q).1 (h.symm.trans hp)).symm
  | some x =>
    apply (nativeCompare_eq p q).1
    rw [nativeCompare_finite hp (h.symm.trans hp)]
    exact compare_eq_iff_eq.mpr rfl

end Silmaril.Proofs.Numeric.Unum.TypeIII
