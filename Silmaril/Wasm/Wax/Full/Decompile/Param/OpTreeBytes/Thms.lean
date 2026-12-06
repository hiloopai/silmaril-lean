module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeBytes

@[expose] public section

/-! # Byte entry for every operator-tree module

The production byte front end `Convert.decompileBytes` (certified decoding and validation, then
decompile) reads the bytes of `treeMod t (e.code t)` as `treeAst t e`, for every integer type and
every tree.

* `treeMod_valid`, `treeMod_withinLocalsLimit`: the side conditions, with no hypotheses;
* `decompileBytes_treeMod_of_encodes`: the only premise is that the bytes encode the module in the
  Core binary grammar (`Binary.Core.Encodes`, any encoding forms);
* `decompileBytes_treeMod_of_encoded`: the only premise is that the production encoder
  `encodeModule?` succeeds on the module.

Not claimed here:

* that the encoder succeeds. It cannot succeed on every tree: `encU32` rejects section and code
  sizes of `2^32` or more. Any definedness result needs a size bound, such as on the encoded
  body, and belongs to the bytes lane;
* any canonical-form statement about the bytes;
* lowering, or a byte-to-byte round trip.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Every operator-tree module is valid. -/
theorem treeMod_valid (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Validation.ModuleValid (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeBytes.treeMod_valid t e

/-- Its sole function has no locals. -/
theorem treeMod_withinLocalsLimit (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeBytes.treeMod_withinLocalsLimit t e

/-- **Byte entry from the grammar**: any bytes that encode the module decompile to `treeAst t e`. -/
theorem decompileBytes_treeMod_of_encodes {t : Silmaril.Wasm.IntType} {e : OpTree} {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (treeMod t (e.code t))) :
    Convert.decompileBytes bytes = .ok (treeAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeBytes.decompileBytes_of_encodes he

/-- **Byte entry from the production encoder**: when `encodeModule?` succeeds, its bytes decompile
to `treeAst t e`. -/
theorem decompileBytes_treeMod_of_encoded {t : Silmaril.Wasm.IntType} {e : OpTree} {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (treeMod t (e.code t)) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (treeAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeBytes.decompileBytes_of_encoded henc

end Silmaril.Wasm.Wax.Full.Decompile.Param
