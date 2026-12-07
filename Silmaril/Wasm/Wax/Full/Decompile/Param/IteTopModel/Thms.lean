module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteTopModel

/-! # The shared all-`i32` `if` model: identities, decompilation and target read-back

* `iMod_eq`: the decompiler profile's module `iMod c a b` is `treeMod .i32` of #9505's
  `iteTopCode .i32 c a b` (`rfl`).
* `ast_i`: the decompiled AST is `boundModuleAst .i32 [iWax c a b]`. It is the shared
  single-function shape, with the one body statement `if c => i32 { a } else { b }`.
* `decompile_i`: production `Convert.decompile` returns `iAst c a b`. This is an instance of
  `decompile_etreesMod`; its typing premise holds because each `BTree` is an `i32` tree, which
  makes the condition `i32`.
* `textCore_renderModule_itLowered`: Wax's native rendering of the lowered model reads back as
  `iMod c a b`. This is #9505 at `i32`, under the width bounds `29`/`28`/`28`.

It holds for every tree triple, rotations included. The source prefix, elaboration and production
lowering are not proved here: `Task.lowerIT` is only a stated premise. There is no `compileWat`,
validation or semantic claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

theorem iMod_eq (c a b : BTree) : iMod c a b = treeMod .i32 (iteTopCode .i32 c a b) := rfl

/-- **The decompiled AST** has the one body statement `iWax c a b`. -/
theorem ast_i (c a b : BTree) : iAst c a b = boundModuleAst .i32 [iWax c a b] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopModel.ast_i c a b

/-- **Decompilation** of the `if` model. -/
theorem decompile_i (c a b : BTree) : Convert.decompile (iMod c a b) = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopModel.decompile_i c a b

/-- **Target read-back**: Wax's native rendering of `itLowered c a b` reads back as `iMod c a b`. -/
theorem textCore_renderModule_itLowered (c a b : BTree) (hc : c.blockDepth ≤ 29)
    (ha : a.blockDepth ≤ 28) (hb : b.blockDepth ≤ 28) :
    ∃ txt, Wat.renderModule .plain (itLowered c a b) = .ok txt ∧
      CoreWat.textCore txt = some (iMod c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopModel.textCore_renderModule_itLowered c a b hc ha hb

end Silmaril.Wasm.Wax.Full.Decompile.Param
