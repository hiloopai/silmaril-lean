module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BytesThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BytesTests

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

example {b : BitVec 32} {bytes : ByteArray}
    (hv : Validation.ModuleValid (constI32 b))
    (hmax : Silmaril.Wasm.Binary.Core.WithinLocalsLimit (constI32 b))
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (constI32 b)) :
    Convert.decompileBytes bytes = .ok (constAst b) :=
  decompileBytes_constI32_of_encodes hv hmax he

example {b : BitVec 32} {bs : List UInt8}
    (hv : Validation.ModuleValid (constI32 b))
    (hmax : Silmaril.Wasm.Binary.Core.WithinLocalsLimit (constI32 b))
    (henc : Binaryen.Exe.encodeModule? (constI32 b) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) :=
  decompileBytes_constI32_of_encoded hv hmax henc

end Silmaril.Wasm.Wax.Full.Decompile.Param.BytesTests
