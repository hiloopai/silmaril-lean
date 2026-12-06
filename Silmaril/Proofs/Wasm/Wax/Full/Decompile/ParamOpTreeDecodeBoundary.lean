module

public import Silmaril.Wasm.Binary.Core.Canonical.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeBytes.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeDecodeBoundary

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The certified encoder output decodes to the exact operator-tree module. -/
theorem decode_treeMod_of_encoded {t : IntType} {e : OpTree} {bs : List UInt8}
    (henc : Binaryen.Exe.encodeModule? (treeMod t (e.code t)) = .ok bs) :
    decode? ⟨bs.toArray⟩ = some (treeMod t (e.code t)) :=
  decode?_encodeModule? henc (treeMod_withinLocalsLimit t e)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeDecodeBoundary
