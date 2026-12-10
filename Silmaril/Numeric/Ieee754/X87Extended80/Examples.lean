module

import Silmaril.Numeric.Ieee754.X87Extended80.Thms

/-! # Kernel checks of the x87 word layout, exceptional encodings and normalization -/

namespace Silmaril.Numeric.Ieee754.X87Extended80

example : (⟨0xBFFF, 0x8000000000000001⟩ : X87Extended80).toBits =
    0xBFFF8000000000000001#80 := by decide +kernel

example : ofBits 0xFFFF4000000000000001#80 = ⟨0xFFFF, 0x4000000000000001⟩ :=
  by decide +kernel

example : (pack true (2 ^ 15 + 17) (2 ^ 64 + 23)).fields = ⟨true, 17, 23⟩ :=
  by decide +kernel

example : zero false ≠ zero true ∧ (zero true).classify = .zero := by decide +kernel
example : (infinity true).datum = .inf true := by decide +kernel
example : indefinite.classify = .quietNaN := by decide +kernel

example : (pack false 0 0x7FFFFFFFFFFFFFFF).classify = .denormal := by decide +kernel
example : (pack true 0 0x8000000000000001).classify = .pseudoDenormal := by decide +kernel
example : (pack true 0 0x8000000000000001).canonical? = some ⟨0x8001, 0x8000000000000001⟩ :=
  by decide +kernel
example : (pack true 1 0x8000000000000000).classify = .normal := by decide +kernel
example : (pack false 0x7FFE 0).classify = .unnormal := by decide +kernel

example : (infinity false).classify = .infinity := by decide +kernel
example : (pack false 0x7FFF 0).classify = .pseudoInfinity := by decide +kernel
example : (pack false 0x7FFF 0x4000000000000000).classify = .pseudoNaN := by decide +kernel
example : (pack false 0x7FFF 0x4000000000000000).canonical? = none := by decide +kernel
example : (pack false 0x7FFF 0x8000000000000001).classify = .signalingNaN := by decide +kernel
example : (pack true 0x7FFF 0x8000000000000001).canonical? =
    some ⟨0xFFFF, 0x8000000000000001⟩ := by decide +kernel

example : (pack false 0x3FFF 0x8000000000000001).datum =
    .fin false (1 + (2 : ℚ) ^ (-63 : Int)) := by decide +kernel

example : (pack false 0x7FFF 0x8000000000000001).datum = .nan true := by decide +kernel
example : indefinite.datum = .nan false := by decide +kernel

end Silmaril.Numeric.Ieee754.X87Extended80
