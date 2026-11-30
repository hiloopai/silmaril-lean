module

public import Silmaril.Elf.Corpus.SqliteDiagnosticB.Defs
import Init.Omega

/-! The shared result proofs use the normalized evaluators, without inspecting
either image, ABI state, or machine trace. -/

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticB

open Silmaril.Elf.Corpus.SqliteDiagnosticB

theorem absEval_sound (x : BitVec 32) : absEval x = abs32 x := by
  have minValue : x.toInt = -2147483648 ↔ x = 0x80000000#32 := by
    constructor
    · intro h
      rw [← BitVec.ofInt_toInt (x := x), h]
      rfl
    · rintro rfl
      decide
  by_cases nonneg : 0 ≤ x.toInt
  · have sign : x.msb = false := by simp [BitVec.msb_eq_toInt, Int.not_lt.mpr nonneg]
    simp [absEval, abs32, sign, nonneg]
  · have sign : x.msb = true := by simp [BitVec.msb_eq_toInt, Int.lt_of_not_ge nonneg]
    by_cases min : x = 0x80000000#32
    · subst x
      decide
    · have notMin : x.toInt ≠ -2147483648 := fun h => min (minValue.mp h)
      simp [absEval, abs32, sign, nonneg, min, notMin, BitVec.ofInt_neg]

private def digitAlphabet : List (BitVec 32) :=
  [0x30#32, 0x31#32, 0x32#32, 0x33#32, 0x34#32, 0x35#32, 0x36#32, 0x37#32, 0x38#32, 0x39#32,
    0x41#32, 0x42#32, 0x43#32, 0x44#32, 0x45#32, 0x46#32,
    0x61#32, 0x62#32, 0x63#32, 0x64#32, 0x65#32, 0x66#32]

private theorem memAlphabet {x : BitVec 32} (h : isHex x) : x ∈ digitAlphabet := by
  simp only [isHex, BitVec.le_def, BitVec.toNat_ofNat] at h
  simp only [digitAlphabet, List.mem_cons, List.not_mem_nil, or_false,
    ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  omega

theorem hexEval_sound (x : BitVec 32) (h : isHex x) : hexEval x = hexDigit x := by
  have checked : digitAlphabet.all (fun a => hexEval a == hexDigit a) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp checked x (memAlphabet h))

theorem walEval_sound (x : BitVec 32) : walEval x = framePage x := by
  apply BitVec.eq_of_toNat_eq
  simp only [walEval, framePage, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_add,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega

end Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticB
