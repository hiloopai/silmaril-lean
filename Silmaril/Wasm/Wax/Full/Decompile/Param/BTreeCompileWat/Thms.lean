module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeCompileWat

/-! # Production `compileWat` on the rotation-free block subprofile, read back

This composes the merged steps for the block subprofile `bMod t e`, with no new premise:

* the source prefix (`sourcePrefix_noRot`, EBlock): production `Convert.decompile` returns
  `bAst t e`, `Render.render` prints it as `str`, and `parseString str` is `bAst t e` up to
  locations;
* **condition-freeness** (`occModule_bAst`, proved here by induction on the tree): `bAst t e`
  has no conditions, so `compileWat` takes its condition-free branch;
* the located lowering driver (`lowerBT_of`, #9470): every parse equal to `bAst t e` up to
  locations lowers to exactly `btLowered t e`;
* the seam (`compileWat_of_parse_lower`): `compileWat {} .plain` is then Wax's own
  `Wat.renderModule .plain (btLowered t e)`;
* the WAT read-back (`textCore_renderModule_btLowered`, #9478): that text renders and
  `CoreWat.textCore` reads it back as `bMod t e`.

**The three bounds are explicit and independent:**
* `e.NoRot`, the source prefix's bound (no rotation operators);
* `e.depth + 2 ≤ Lower.dispatchFuel`, the shared dispatcher-fuel bound of #9470's driver;
* `e.blockDepth ≤ 29`, the WAT width bound (#9478): the printed body's lines fit unwrapped.

`compileWat_readback_bt`: under these, production decompile, render and `compileWat` take
`bMod t e` to WAT text, and `CoreWat.textCore` reads that text back as `bMod t e`. The read-back
is the identifier-form text read by the source elaborator. There is no binary, validation or
semantic claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-- **The decompiled AST has no conditions.** -/
theorem occModule_bAst (t : Silmaril.Wasm.IntType) (e : BTree) : occModule (bAst t e) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeCompileWat.occModule_bAst t e

/-- **`compileWat` on the decompiled, rendered source** is Wax's rendering of `btLowered t e`. -/
theorem compileWat_render_bAst (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hd : e.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ str, Convert.decompile (bMod t e) = .ok (bAst t e) ∧ Render.render (bAst t e) = .ok str ∧
      Pipeline.compileWat {} .plain str.toUTF8 =
        (Wat.renderModule .plain (btLowered t e)).mapError .encode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeCompileWat.compileWat_render_bAst t e hr hd

/-- **Production decompile, render and `compileWat`, read back as the module.** -/
theorem compileWat_readback_bt (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hd : e.depth + 2 ≤ Lower.dispatchFuel) (hw : e.blockDepth ≤ 29) :
    ∃ str txt, Convert.decompile (bMod t e) = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧
      Pipeline.compileWat {} .plain str.toUTF8 = .ok txt ∧
      CoreWat.textCore txt = some (bMod t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeCompileWat.compileWat_readback_bt t e hr hd hw

end Silmaril.Wasm.Wax.Full.Decompile.Param
