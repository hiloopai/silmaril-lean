module

import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
import Silmaril.Wasm.Binaryen.Exe.Encode
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
meta import Silmaril.Wasm.Binaryen.Exe.Encode

/-! # Executable evidence for the conditional pipeline theorem

These `#guard`s run in the interpreter, not the kernel. For representative literals (zero, small,
negative, and both `i32` extremes), the production `RoundTrip.pipeline` returns the original
`constI32 b`, compared through the certified encoder. This is evidence that the lowering
hypotheses of `pipeline_constI32_of` are consistent with production behaviour, not a proof of
them. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CompileTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def roundTrips (v : Int) : Bool :=
  let b := BitVec.ofInt 32 v
  match RoundTrip.pipeline (constI32 b), Silmaril.Wasm.Binaryen.Exe.encodeModule? (constI32 b) with
  | .ok w, .ok bs => match Silmaril.Wasm.Binaryen.Exe.encodeModule? w with
    | .ok bs' => bs == bs'
    | .error _ => false
  | _, _ => false

#guard roundTrips 0
#guard roundTrips 7
#guard roundTrips (-5)
#guard roundTrips (-2147483648)
#guard roundTrips 2147483647

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CompileTests
