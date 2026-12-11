module

import Silmaril.Numeric.Ieee754.NaNBox48.Thms

/-! # Storage and rejection examples, evaluated in the kernel -/

open Silmaril.Numeric.Ieee754 (Binary64)
open Silmaril.Numeric.Ieee754.NaNBox48

example : (encode 0#48).bits = 0x7ff9000000000000#_ := by decide +kernel
example : (encode 0xffffffffffff#48).bits = 0x7ff9ffffffffffff#_ := by decide +kernel
example : decode ⟨0x7ff9800000000001#_⟩ = some 0x800000000001#48 := by decide +kernel
example : (encode 0#48).datum = .nan false := by decide +kernel
example : decode (Binary64.equivF64.symm (Binary64.equivF64 (encode 0xabcdef123456#48))) =
    some 0xabcdef123456#48 := by decide +kernel

-- Zero, a finite number, infinity, signaling NaN and other quiet NaN prefixes.
example : decode ⟨0#_⟩ = none := by decide +kernel
example : decode ⟨0x3ff9000000000001#_⟩ = none := by decide +kernel
example : decode ⟨0x7ff0000000000000#_⟩ = none := by decide +kernel
example : decode ⟨0x7ff1000000000001#_⟩ = none := by decide +kernel
example : decode ⟨0x7ff8000000000000#_⟩ = none := by decide +kernel
example : decode ⟨0x7ffa000000000001#_⟩ = none := by decide +kernel
example : decode ⟨0xfff9000000000001#_⟩ = none := by decide +kernel
example : decode ⟨0xffffffff3f800000#_⟩ = none := by decide +kernel

-- Even adding zero loses the tag under Binary's arithmetic NaN policy.
example : (encode 42#48 + 0).bits = 0x7ff8000000000000#_ := by decide +kernel
example : decode (encode 42#48 + 0) = none := by decide +kernel
