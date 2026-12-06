module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeDecodeBoundaryThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeDecodeBoundaryTests

open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param

example {t : Silmaril.Wasm.IntType} {e : OpTree} {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (treeMod t (e.code t)) = .ok bs) :
    decode? ⟨bs.toArray⟩ = some (treeMod t (e.code t)) :=
  decode_treeMod_of_encoded henc

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeDecodeBoundaryTests
