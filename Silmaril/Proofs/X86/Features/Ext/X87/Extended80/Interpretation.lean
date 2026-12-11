module

public import Silmaril.Numeric.Ieee754.X87Extended80.Thms
public import Silmaril.X86.Features.Ext.X87.Arith

public section

namespace Silmaril.Proofs.X86.Features.Ext.X87.Extended80

open Silmaril.Numeric.Ieee754 hiding classify
open Silmaril.X86.Features.Fpu

theorem classify_toBits (x : X87Extended80) :
    classify x.toBits =
      match x.classify with
      | .zero => .zero x.sign
      | .denormal | .pseudoDenormal | .normal =>
        .fin x.sign x.significand.toNat ((max x.exponent 1 : Nat) - (16446 : Int))
      | .infinity => .inf x.sign
      | .quietNaN | .signalingNaN => .nan x.toBits
      | .unnormal | .pseudoInfinity | .pseudoNaN => .unsupported := by
  simp only [classify, sign80, exp80, sig80, X87Extended80.signOfBits_toBits,
    X87Extended80.exponentOfBits_toBits, X87Extended80.ofBits_toBits, ge_iff_le,
    ← X87Extended80.integerBit_eq]
  by_cases h₀ : x.exponent = 0
  · rw [X87Extended80.classify_exp_zero x h₀]
    simp only [h₀, ↓reduceIte]
    split_ifs <;> rfl
  by_cases hm : x.exponent = 0x7FFF
  · rw [X87Extended80.classify_exp_max x hm]
    simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
    split_ifs <;> rfl
  rw [X87Extended80.classify_exp_mid x h₀ hm, max_eq_left (by omega : 1 ≤ x.exponent)]
  cases x.integerBit <;> simp [h₀, hm]

theorem datum_of_fin (x : X87Extended80) (s : Bool) (m : Nat) (e : Int)
    (h : classify x.toBits = .fin s m e) :
    x.datum = .fin s ((m : ℚ) * 2 ^ e) := by
  rw [classify_toBits] at h
  cases hc : x.classify <;> simp only [hc, reduceCtorEq, Val.fin.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> exact X87Extended80.datum_finite x (by simp [hc])

theorem isDenormal80_toBits (x : X87Extended80) :
    isDenormal80 x.toBits = true ↔ x.classify = .denormal ∨ x.classify = .pseudoDenormal := by
  simp only [isDenormal80, exp80, sig80, X87Extended80.exponentOfBits_toBits,
    X87Extended80.ofBits_toBits, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  by_cases h : x.exponent = 0
  · rw [X87Extended80.classify_exp_zero x h]
    split_ifs <;> simp_all
  by_cases hm : x.exponent = 0x7FFF
  · rw [X87Extended80.classify_exp_max x hm]
    split_ifs <;> simp_all
  rw [X87Extended80.classify_exp_mid x h hm]
  split_ifs <;> simp_all

theorem isNaN80_toBits (x : X87Extended80) :
    isNaN80 x.toBits = Std.X87.isNaN .hardware x.fields := by
  unfold isNaN80 Std.X87.isNaN
  rw [classify_toBits]
  unfold X87Extended80.classify
  cases Std.X87.classify x.fields <;> rfl

theorem isSNaN80_toBits (x : X87Extended80) :
    isSNaN80 x.toBits = true ↔ x.classify = .signalingNaN := by
  have hbit : x.toBits.getLsbD 62 = x.significand.toNat.testBit 62 := by
    unfold X87Extended80.toBits
    rw [BitVec.getLsbD_append]
    rfl
  unfold isSNaN80
  rw [classify_toBits, hbit]
  by_cases h : x.exponent = 0
  · rw [X87Extended80.classify_exp_zero x h]
    split_ifs <;> simp
  by_cases hm : x.exponent = 0x7FFF
  · rw [X87Extended80.classify_exp_max x hm]
    split_ifs <;> simp_all
  rw [X87Extended80.classify_exp_mid x h hm]
  split_ifs <;> simp

end Silmaril.Proofs.X86.Features.Ext.X87.Extended80
