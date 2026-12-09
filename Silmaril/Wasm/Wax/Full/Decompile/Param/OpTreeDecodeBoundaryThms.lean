module

public import Silmaril.Wasm.Binary.Core.Canonical.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeBytes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeDecodeBoundary

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binary.Core

/-- Production encoder output is read back as the same operator-tree module.
This is conditional on encoder success. -/
theorem decode_treeMod_of_encoded {t : Silmaril.Wasm.IntType} {e : OpTree} {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (treeMod t (e.code t)) = .ok bs) :
    decode? ⟨bs.toArray⟩ = some (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeDecodeBoundary.decode_treeMod_of_encoded henc

end Silmaril.Wasm.Wax.Full.Decompile.Param
