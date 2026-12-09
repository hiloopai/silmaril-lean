module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeBytes

@[expose] public section

/-! # Rotation-free `BTree` modules from bytes, through Wax, back to Core

**Byte entry.** Production `Convert.decompileBytes` runs certified decoding and validation, then
decompile. It reads bytes of `bMod t e` as the decompiled AST `bAst t e` (`EBlock`). This needs
**no hypothesis on the tree**:
* `decompileBytes_bMod_of_encodes`: any bytes in the Core binary grammar of the module
  (`Binary.Core.Encodes`, any encoding forms);
* `decompileBytes_bMod_of_encoded`: the bytes the production encoder writes, whenever
  `encodeModule?` succeeds.

The decoder's locals limit is discharged, because `bMod t e` declares no locals
(`bMod_withinLocalsLimit`). Validation enters only through `decompileBytes`'s own check, which
`decompile_b` passes.

**From bytes to Core.** `bytes_compileCore_bt` (and `…_of_encoded`) continue from those bytes
through production render and `parseString` to production `RoundTrip.compileCore` (lower, resolve,
Core projection), which returns **`bMod t e` itself**. It composes:
* the source prefix `sourcePrefix_noRot`;
* the located lowering driver `lowerBT_of`;
* the exact Core resolver `resolveToCore_btLowered`.

The premises are the same as `pipeline_bt`'s: `e.NoRot` and the shared bound
`e.depth + 2 ≤ Lower.dispatchFuel`. That bound covers both production dispatchers, and it is real.

**Not claimed.**
* That the encoder succeeds on `bMod t e`. The `_of_encoded` forms take its success as a premise.
* Any statement that re-encoding gives the original bytes. This is not a canonical-byte or
  fixpoint statement; the decoder accepts every `Encodes` form, not only the encoder's.
* Arbitrary input bytes outside the grammar of `bMod t e`.
* Semantics. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `bMod t e` declares no locals, so it is within the decoder's locals limit. -/
theorem bMod_withinLocalsLimit (t : Silmaril.Wasm.IntType) (e : BTree) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (bMod t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeBytesP.withinLocalsLimit_b t e

/-- **Byte entry from the grammar**: any bytes encoding `bMod t e` decompile to `bAst t e`. -/
theorem decompileBytes_bMod_of_encodes {t : Silmaril.Wasm.IntType} {e : BTree} {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (bMod t e)) :
    Convert.decompileBytes bytes = .ok (bAst t e) :=
  decompileBytes_of_encodes_decompile (decompile_b t e) (bMod_withinLocalsLimit t e) he

/-- **Byte entry from the production encoder.** -/
theorem decompileBytes_bMod_of_encoded {t : Silmaril.Wasm.IntType} {e : BTree} {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod t e) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (bAst t e) :=
  decompileBytes_of_encoded_decompile (decompile_b t e) (bMod_withinLocalsLimit t e) henc

/-- **From bytes in the grammar to Core**: decompile, render, parse, then production
`compileCore` returns `bMod t e`, under `NoRot` and the shared bound. -/
theorem bytes_compileCore_bt {t : Silmaril.Wasm.IntType} {e : BTree} {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (bMod t e))
    (hr : e.NoRot = true) (hd : e.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ str p, Convert.decompileBytes bytes = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧ parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (bMod t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeBytesP.bytes_compileCore_of_decompileBytes
    (decompileBytes_bMod_of_encodes he) hr hd

/-- **From the encoder's bytes to Core.** -/
theorem bytes_compileCore_bt_of_encoded {t : Silmaril.Wasm.IntType} {e : BTree} {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod t e) = .ok bs)
    (hr : e.NoRot = true) (hd : e.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ str p, Convert.decompileBytes ⟨bs.toArray⟩ = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧ parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (bMod t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeBytesP.bytes_compileCore_of_decompileBytes
    (decompileBytes_bMod_of_encoded henc) hr hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
