module

import Silmaril.Wasm.Wax.Full.LexInt.Float.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.Float.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

/-! # Emitted float magnitudes against the production lexer (executable evidence)

`#guard` runs in the interpreter, not the kernel. For sample `f32` and `f64` bit patterns,
`lex` of the emitted magnitude followed by `;` yields `floatMagTok mag` then `.semi`. The samples
are unsigned magnitudes only: zero, one, subnormals, extremes, the infinity magnitude, and quiet,
signalling and maximal NaN payloads. Signed literals are checked in `LexInt.NumModule.Tests`. The
theorems for every bit pattern are in `LexInt.Float.Thms`. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.Float.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

def ok (e m bits : Nat) : Bool :=
  let mag := Decompile.Convert.floatMagnitude e m bits
  match lex (mag ++ ";").toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == [floatMagTok mag, .semi, .eof]
  | .error _ => false

#guard [0x00000000, 0x3f800000, 0x00000001, 0x007fffff, 0x7f7fffff, 0x7f800000, 0x7fc00000,
  0x7f800001, 0x7fffffff, 0x40490fdb].all (ok 8 23)
#guard [0x0, 0x3ff0000000000000, 0x1, 0x7fefffffffffffff, 0x7ff0000000000000,
  0x7ff8000000000000, 0x7ff0000000000001, 0x400921fb54442d18].all (ok 11 52)

end Silmaril.Wasm.Wax.Full.LexInt.Float.Tests
