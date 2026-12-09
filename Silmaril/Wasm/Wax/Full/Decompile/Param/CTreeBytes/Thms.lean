module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeCompileWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeBytes

@[expose] public section

/-! # Constant trees from bytes, through Wax and WAT, back to Core

The production byte front end `Convert.decompileBytes` (certified decoding and validation, then
decompile) reads the bytes of `treeMod t c.code` as `ctreeAst t c`. That composes with the
constant-tree WAT round trip, whose lowering premise `lowerCTree_of` discharges.

* `decompileBytes_ctreeMod_of_encodes`: any bytes in the Core binary grammar of the module
  (`Binary.Core.Encodes`, any encoding forms) decompile to `ctreeAst t c`. This needs no
  hypothesis on the tree.
* `decompileBytes_ctreeMod_of_encoded`: the bytes of the production encoder, whenever
  `encodeModule?` succeeds, decompile to `ctreeAst t c`.
* `decompileBytes_compileWat_readback_ctree` (and `…_of_encoded`): from those bytes, production
  render, `Pipeline.compileWat {} .plain` and `CoreWat.textCore` return `treeMod t c.code`, under
  `c.toK.elabDepth ≤ 99998`.

**Not claimed.**
* That the encoder succeeds. That needs a size bound and belongs to the bytes lane.
* Any canonical-byte statement about re-encoding.
* Any semantic claim.

Validation enters only through `decompileBytes`'s own check, which `decompile_ctreeMod` passes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- The sole function of a constant-tree module declares no locals. -/
theorem ctreeMod_withinLocalsLimit (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (treeMod t c.code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeBytesP.withinLocalsLimit t c

/-- **Byte entry from the grammar**: any bytes encoding the module decompile to `ctreeAst t c`. -/
theorem decompileBytes_ctreeMod_of_encodes {t : Silmaril.Wasm.IntType} {c : CTree t}
    {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (treeMod t c.code)) :
    Convert.decompileBytes bytes = .ok (ctreeAst t c) :=
  decompileBytes_of_encodes_decompile (decompile_ctreeMod t c) (ctreeMod_withinLocalsLimit t c) he

/-- **Byte entry from the production encoder.** -/
theorem decompileBytes_ctreeMod_of_encoded {t : Silmaril.Wasm.IntType} {c : CTree t}
    {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (treeMod t c.code) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ctreeAst t c) :=
  decompileBytes_of_encoded_decompile (decompile_ctreeMod t c) (ctreeMod_withinLocalsLimit t c) henc

/-- **From bytes in the grammar**: decompile, render, `compileWat` and read back as the module. -/
theorem decompileBytes_compileWat_readback_ctree {t : Silmaril.Wasm.IntType} {c : CTree t}
    {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (treeMod t c.code))
    (hd : c.toK.elabDepth ≤ 99998) :
    ∃ a s, Convert.decompileBytes bytes = .ok a ∧ Render.render a = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ctreeWaxText t c) ∧
      CoreWat.textCore (ctreeWaxText t c) = some (treeMod t c.code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeBytesP.readback
    (decompileBytes_ctreeMod_of_encodes he) hd

/-- **From the encoder's bytes**: decompile, render, `compileWat` and read back as the module. -/
theorem decompileBytes_compileWat_readback_ctree_of_encoded {t : Silmaril.Wasm.IntType}
    {c : CTree t} {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (treeMod t c.code) = .ok bs)
    (hd : c.toK.elabDepth ≤ 99998) :
    ∃ a s, Convert.decompileBytes ⟨bs.toArray⟩ = .ok a ∧ Render.render a = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ctreeWaxText t c) ∧
      CoreWat.textCore (ctreeWaxText t c) = some (treeMod t c.code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeBytesP.readback
    (decompileBytes_ctreeMod_of_encoded henc) hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
