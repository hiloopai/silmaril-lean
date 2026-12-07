module

public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs

/-! # Executable samples of the magnitude the negated `f32` constant carries

`F32NegCastLower.elabWith_lowerWith_f32NegCast_bits` lowers `(-floatMag 8 23 b.toNat : f32)` to
`.const (.f32 ("-" ++ floatMag 8 23 b.toNat))`. These samples fix the text for three negative bit
patterns. They are evaluated with `#guard` (not kernel-checked), and are spellings only, with no
bit-level reading claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastLower.Tests

open Silmaril.Wasm.Wax.Full.Decompile.Param

-- `-1.0` (`0xBF800000`): the emitted constant text is `-0x1.000000p+0`.
#guard "-" ++ floatMag 8 23 0xBF800000 = "-0x1.000000p+0"

-- The smallest negative subnormal (`0x80000001`).
#guard "-" ++ floatMag 8 23 0x80000001 = "-0x0.000002p-126"

-- Negative zero (`0x80000000`).
#guard "-" ++ floatMag 8 23 0x80000000 = "-0x0p+0"

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastLower.Tests
