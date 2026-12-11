module

public import Silmaril.Numeric.Approx.Constants.Defs
import Silmaril.Numeric.Ieee754.X87Extended80.Thms

/-! # Finite checks of the rational certificates -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Constants

open Silmaril.Numeric.Approx.Constants
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

theorem binade_bounds (c : Constant) (hx : c.bounds.Contains c.real) :
    (2 : ℝ) ^ c.binade < c.real ∧ c.real < (2 : ℝ) ^ (c.binade + 1) := by
  have h : (2 : ℚ) ^ c.binade ≤ c.bounds.lo ∧ c.bounds.hi ≤ (2 : ℚ) ^ (c.binade + 1) := by
    cases c <;> decide +kernel
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_lt_of_le hx.2 ?_⟩
  · simpa using (Rat.cast_le (K := ℝ)).mpr h.1
  · simpa using (Rat.cast_le (K := ℝ)).mpr h.2

theorem binary_bounds (c : Constant) {f : BinFormat} (hf : f ∈ binaryFormats) :
    c.bounds.BinaryOK f ∧
      c.bounds.error (c.bounds.magnitude f) ≤ (2 : ℚ) ^ (c.binade - (f.prec : ℤ)) := by
  simp only [binaryFormats, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> decide +kernel

theorem extended80_decoded (c : Constant) :
    c.extended80.datum = .fin false (c.bounds.magnitude .x87Extended) ∧
    c.extended80.canonical? = some c.extended80 := by
  cases c <;> decide +kernel

theorem extended80_rep {b : X87Extended80} {s : Bool} {q : ℚ}
    (h : b.datum = .fin s q) : BinFormat.x87Extended.grid.Rep q := by
  have hc : b.classify = .zero ∨ b.classify = .denormal ∨
      b.classify = .pseudoDenormal ∨ b.classify = .normal := by
    unfold X87Extended80.datum X87.decode at h
    unfold X87Extended80.classify
    cases he : X87.classify b.fields <;> simp_all
  rw [X87Extended80.datum_finite b hc] at h
  refine ⟨b.significand.toNat, (max b.exponent 1 : Nat) - (16446 : Int), ?_, ?_,
    (Datum.fin.inj h).2.symm⟩
  · exact b.significand.toFin.isLt
  · change ∀ l ∈ some (-16445 : ℤ), l ≤ _
    simp only [Option.mem_def, Option.some.injEq]
    omega

end Silmaril.Proofs.Numeric.Approx.Constants
