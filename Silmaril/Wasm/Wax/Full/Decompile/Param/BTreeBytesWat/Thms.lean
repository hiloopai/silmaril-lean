module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeCompileWat.Thms

/-! # Rotation-free `BTree` from bytes, through WAT text, back to Core

This composes two merged results and adds no decoder, encoder or WAT proof:
* `BTreeBytes` (#9480): bytes that `Encodes` `bMod t e` decompile to `bAst t e`
  (`decompileBytes_bMod_of_encodes`). The same holds for the production encoder's bytes
  (`decompileBytes_bMod_of_encoded`).
* `BTreeCompileWat` (#9481): `bAst t e` renders as `str`. Production `compileWat {} .plain` turns
  `str` into WAT text, and `CoreWat.textCore` reads that text back as `bMod t e`
  (`compileWat_readback_bt`).

So binary input decompiles, renders, compiles to WAT text and reads back as exactly the module.
All four bounds are explicit:
* the byte premise: `Encodes bytes.data.toList (bMod t e)`, or `encodeModule? (bMod t e) = .ok bs`;
* `e.NoRot`;
* the shared dispatcher fuel `e.depth + 2 ≤ Lower.dispatchFuel`;
* the WAT width bound `e.blockDepth ≤ 29`.

The production encoder's success on `bMod t e` and the exact-bytes fixpoint are separate (#8720,
2e134656's encoder lane). They are premises here, not results. The read-back is the
identifier-form text read by the source elaborator. There is no validation or semantic claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Bytes in the grammar, through WAT text, back to Core.** -/
theorem bytes_compileWat_readback_bt {t : Silmaril.Wasm.IntType} {e : BTree} {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (bMod t e))
    (hr : e.NoRot = true) (hd : e.depth + 2 ≤ Lower.dispatchFuel) (hw : e.blockDepth ≤ 29) :
    ∃ str txt, Convert.decompileBytes bytes = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧
      Pipeline.compileWat {} .plain str.toUTF8 = .ok txt ∧
      CoreWat.textCore txt = some (bMod t e) :=
  let ⟨str, txt, _, h⟩ := compileWat_readback_bt t e hr hd hw
  ⟨str, txt, decompileBytes_bMod_of_encodes he, h⟩

/-- **The production encoder's bytes, through WAT text, back to Core.** -/
theorem bytes_compileWat_readback_bt_of_encoded {t : Silmaril.Wasm.IntType} {e : BTree}
    {bs : List UInt8} (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod t e) = .ok bs)
    (hr : e.NoRot = true) (hd : e.depth + 2 ≤ Lower.dispatchFuel) (hw : e.blockDepth ≤ 29) :
    ∃ str txt, Convert.decompileBytes ⟨bs.toArray⟩ = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧
      Pipeline.compileWat {} .plain str.toUTF8 = .ok txt ∧
      CoreWat.textCore txt = some (bMod t e) :=
  let ⟨str, txt, _, h⟩ := compileWat_readback_bt t e hr hd hw
  ⟨str, txt, decompileBytes_bMod_of_encoded henc, h⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
