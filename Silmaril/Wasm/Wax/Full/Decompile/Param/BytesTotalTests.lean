module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BytesTotalThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BytesTotalTests

open Silmaril.Wasm.Wax.Full.Decompile.Param

example (b : BitVec 32) : Validation.ModuleValid (constI32 b) :=
  constI32_valid b

example (b : BitVec 32) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (constI32 b) :=
  constI32_withinLocalsLimit b

example (b : BitVec 32) : ∃ v, Input.ofModule (constI32 b) = .ok v :=
  constI32_input_ok b

end Silmaril.Wasm.Wax.Full.Decompile.Param.BytesTotalTests
