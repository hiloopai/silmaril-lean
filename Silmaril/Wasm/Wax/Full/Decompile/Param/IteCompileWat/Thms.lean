module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteCompileWat

/-! # Standalone facts for the shared `if` model's `compileWat` composition

Two facts the eventual I5 composition (decompile, render, `compileWat`, read-back) needs. Neither
depends on elaboration or lowering (I2–I4).

* **Condition-freeness** (`occModule_iAst`, `openConds_ite`). The decompiled AST `iAst c a b` has
  no conditions. So any module equal to it up to locations has no open conditions, and production
  `compileWat` takes its condition-free branch on it. This reuses the merged `occInstr_btwax`
  (`BTreeCompileWat`) through `ast_i`, and holds for every tree triple, rotations included.
* **Validity of the input Core model** (`iMod_valid`). The Core module `iMod c a b` is valid
  (`Validation.ModuleValid`). This is an instance of `ETrees.etreesMod_valid`, with the same
  typing premise as `decompile_i`. It holds for every tree triple, rotations included.

  This is a fact about the **input** model that the decompiler starts from. It is **not** a step
  of production `compileWat`, which performs no Wasm validation, and it says nothing about the
  validity of `compileWat`'s output.

**The `compileWat` composition (I5)** (`compileWat_render_iAst`, `compileWat_readback_ite`).
Production `Convert.decompile`, `Render.render` and `Pipeline.compileWat {} .plain` take
`iMod c a b` to WAT text, and production `CoreWat.textCore` reads that text back as `iMod c a b`.
It composes, with no premise beyond those listed:
* the source prefix `sourcePrefix_ite` (#9531): decompile, render, and parse back up to locations;
* condition-freeness `openConds_ite` above;
* I4's `lowerIT_of_all` (#9746), discharged by I3: every parse equal to `iAst c a b` up to
  locations lowers to `itLowered c a b`, for every tree triple, rotations included;
* the seam `compileWat_of_parse_lower`;
* the WAT read-back `textCore_renderModule_itLowered` (#9510).

Its hypotheses are exactly:
* the shared fuel bound `iDepth c a b + 2 ≤ Lower.dispatchFuel`, from I4. There is no `iNoRot`;
  rotations are included;
* `c.blockDepth ≤ 29`, `a.blockDepth ≤ 28` and `b.blockDepth ≤ 28`, sufficient WAT printer width
  bounds.

The domain is all-`i32`. The read-back is the identifier-form text read by the source
elaborator. There is no binary, Wasm validation or semantic claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-- **The decompiled AST has no conditions.** -/
theorem occModule_iAst (c a b : BTree) : occModule (iAst c a b) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteCompileWat.occModule_iAst c a b

/-- A module equal to `iAst c a b` up to locations has no open conditions. -/
theorem openConds_ite {c a b : BTree} {p : Module Loc} (hs : SameUpToLoc p (iAst c a b)) :
    Pipeline.openConds p = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteCompileWat.openConds_ite hs

/-- **The input Core model is valid.** This is not a production `compileWat` step. -/
theorem iMod_valid (c a b : BTree) : Silmaril.Wasm.Validation.ModuleValid (iMod c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteCompileWat.iMod_valid c a b

/-- **`compileWat` on the decompiled, rendered source** is Wax's rendering of `itLowered c a b`. -/
theorem compileWat_render_iAst (c a b : BTree) (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) :
    ∃ str, Convert.decompile (iMod c a b) = .ok (iAst c a b) ∧
      Render.render (iAst c a b) = .ok str ∧
      Pipeline.compileWat {} .plain str.toUTF8 =
        (Wat.renderModule .plain (itLowered c a b)).mapError .encode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteCompileWat.compileWat_render_iAst c a b hd

/-- **Production decompile, render and `compileWat`, read back as the module.** -/
theorem compileWat_readback_ite (c a b : BTree) (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hc : c.blockDepth ≤ 29)
    (ha : a.blockDepth ≤ 28) (hb : b.blockDepth ≤ 28) :
    ∃ str txt, Convert.decompile (iMod c a b) = .ok (iAst c a b) ∧
      Render.render (iAst c a b) = .ok str ∧
      Pipeline.compileWat {} .plain str.toUTF8 = .ok txt ∧
      CoreWat.textCore txt = some (iMod c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteCompileWat.compileWat_readback_ite c a b hd hc ha hb

end Silmaril.Wasm.Wax.Full.Decompile.Param
