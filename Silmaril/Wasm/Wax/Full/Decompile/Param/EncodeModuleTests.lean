module

import Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeModuleThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeModuleTests

open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Exe

example (b : BitVec 32) :
    ∃ bs, encCode (Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b]) = .ok bs :=
  constI32_encCode_ok b

end Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeModuleTests
