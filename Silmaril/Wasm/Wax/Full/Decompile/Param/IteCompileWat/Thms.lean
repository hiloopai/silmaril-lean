module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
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

Not here: the lowering premise `Task.lowerIT` (I4), the `compileWat` composition (I5) and any
semantic claim.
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

end Silmaril.Wasm.Wax.Full.Decompile.Param
