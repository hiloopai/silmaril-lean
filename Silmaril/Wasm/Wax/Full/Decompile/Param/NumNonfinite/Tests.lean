module

import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs

/-! # Decompiled float literals against the resolver (executable evidence, not proof)

`#guard` runs in the interpreter, not the kernel. On a small edge set, these check that
`Resolve.floatBits` reads the decompiler's spelling back as the exact bits. The set is ±0, ±1,
±inf, quiet, signalling, minimal and maximal NaN payloads of both signs, both subnormal extremes
and the largest finite value. The finite cases are evidence only: `NumNonfinite.Thms` proves the
non-finite ones for every pattern. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumNonfiniteTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def back (t : Silmaril.Wasm.FloatType) (e m n : Nat) : Bool :=
  match Resolve.floatBits t (signedText (floatNeg e m n) (floatMag e m n)) with
  | .ok v => v == n
  | .error _ => false

#guard [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000,
  0xffc00001, 0x7f800001, 0xffffffff, 0x00000001, 0x807fffff, 0x7f7fffff].all (back .f32 8 23)
#guard [0x0, 0x8000000000000000, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000,
  0xfff0000000000001, 0xffffffffffffffff, 0x1, 0x800fffffffffffff, 0x7fefffffffffffff].all
  (back .f64 11 52)

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumNonfiniteTests
