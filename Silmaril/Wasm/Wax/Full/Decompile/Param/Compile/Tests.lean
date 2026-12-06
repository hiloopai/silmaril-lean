module

import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
import Silmaril.Wasm.Binaryen.Exe.Encode
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
meta import Silmaril.Wasm.Binaryen.Exe.Encode

/-! # Executable regression tests for the constant template's pipeline

These `#guard`s run in the interpreter, not the kernel. For representative literals (zero, small,
negative, and both `i32` extremes), they run the production `RoundTrip.pipeline` on `constI32 b`
and compare the result with `constI32 b` by their certified-encoder bytes
(`Binaryen.Exe.encodeModule?`). They are regression tests on these inputs only. They neither prove
nor formally check the lowering premises of `pipeline_constI32`. -/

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
