module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeResolve

@[expose] public section

/-! # Resolve and Core projection of the block subprofile's lowered target

**The module, with no premise.** `resolveToCore_btLowered`: production resolution and Core
projection (`resolveToCore`) of the explicit lowered module `btLowered t e` return exactly
`bMod t e`. This holds for every `BTree`, including rotations, at either integer type. There is
**no lowering premise**, and no elaboration or typed lowering is involved. Each block resolves to
an unlabelled binary block of value type `t`, and the Bridge maps it to Core
`block (result t) …` around its body's code.

**The conditional pipeline.** `pipeline_bt_of`: production `RoundTrip.pipeline` (decompile,
render, parse, lower, resolve, Core projection) returns `bMod t e` itself. It takes two
premises:
* `e.NoRot`, the source theorem's bound (`roundTrip_sourcePrefix_noRot`);
* the **explicit production lowering premise** `Task.lowerBT t e`: every module `SameUpToLoc` the
  decompiled AST lowers to exactly `btLowered t e`.

`Task.lowerBT` is **not proved here**. Discharging it needs production elaboration of blocks
(`Param/BTreeElab`, another lane) and typed-tree lowering through the located driver.

**A block is not erased.** `bBody_block_not_flat` checks the target on `do i32 { x_0 + x_1; }`.
* Its text code is one result-typed `block` around `x_0 + x_1`'s code.
* Its resolved Core body is `block (result i32) [local.get 0, local.get 1, i32.add]`.
* That is not the flat body of `x_0 + x_1`, so the block is not erased into the surrounding
  code: the target resolves to `bMod` of the block, which differs from the flat tree's `bMod`.

These are structural claims about production's resolve and Core projection stages, not semantic
claims, and they say nothing about bytes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Resolve and Core projection** of the explicit lowered target, with no lowering premise. -/
theorem resolveToCore_btLowered (t : Silmaril.Wasm.IntType) (e : BTree) :
    resolveToCore (btLowered t e) = .ok (bMod t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeResolveP.resolveToCore_btLowered t e

/-- **The production pipeline returns the module**, conditional on `NoRot` and the explicit
lowering premise `Task.lowerBT`. -/
theorem pipeline_bt_of (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hL : Task.lowerBT t e) : RoundTrip.pipeline (bMod t e) = .ok (bMod t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeResolveP.pipeline_bt_of t e hr hL

/-! ## Kernel-checked case: a result-typed block, not a flat body -/

/-- **A result-typed block is not erased.**
* The text code of `do i32 { x_0 + x_1; }` is one unlabelled `block` with value type `i32`
  around the code of `x_0 + x_1`.
* Its Core body is `block (result i32) [local.get 0, local.get 1, i32.add]`, while the flat
  tree `x_0 + x_1` has the body `[local.get 0, local.get 1, i32.add]`.
* Production `resolveToCore` of the target returns `bMod` of the block, with no premise. It is
  not `bMod` of the flat tree. -/
theorem bBody_block_not_flat :
    btTcode .i32 bBody =
      [.block none (some (.valType (tval .i32))) (btTcode .i32 (.bin .add (.local 0) (.local 1)))] ∧
    (bMod .i32 bBody).funcs.map (·.body) =
      [[.block (.value (.num (.int .i32)))
        [.localGet ⟨⟨0, by decide⟩⟩, .localGet ⟨⟨1, by decide⟩⟩, .intBinOp .i32 .add]]] ∧
    (bMod .i32 (.bin .add (.local 0) (.local 1))).funcs.map (·.body) =
      [[.localGet ⟨⟨0, by decide⟩⟩, .localGet ⟨⟨1, by decide⟩⟩, .intBinOp .i32 .add]] ∧
    resolveToCore (btLowered .i32 bBody) = .ok (bMod .i32 bBody) ∧
    bMod .i32 bBody ≠ bMod .i32 (.bin .add (.local 0) (.local 1)) := by
  have h1 : (bMod .i32 bBody).funcs.map (·.body) =
      [[.block (.value (.num (.int .i32)))
        [.localGet ⟨⟨0, by decide⟩⟩, .localGet ⟨⟨1, by decide⟩⟩, .intBinOp .i32 .add]]] := rfl
  have h2 : (bMod .i32 (.bin .add (.local 0) (.local 1))).funcs.map (·.body) =
      [[.localGet ⟨⟨0, by decide⟩⟩, .localGet ⟨⟨1, by decide⟩⟩, .intBinOp .i32 .add]] := rfl
  refine ⟨rfl, h1, h2, resolveToCore_btLowered _ _, fun h => ?_⟩
  have h3 := congrArg (fun m : Silmaril.Wasm.Module => m.funcs.map (·.body)) h
  simp only [h1, h2] at h3
  simp at h3

end Silmaril.Wasm.Wax.Full.Decompile.Param
