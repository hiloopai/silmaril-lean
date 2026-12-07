module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeLowerAt

@[expose] public section

/-! # The located lowering driver for rotation-free `BTree`: `Task.lowerBT`

`lowerBT_of` proves the explicit production lowering premise `Task.lowerBT t e` (`BTreeResolve`).
Production `Lower.lowerModule` returns exactly `btLowered t e` on **every** module
`SameUpToLoc` the decompiled AST `bAst t e`, at any locations, so in particular on the module
`parseString` returns. This is a proof about the actual production function. Nothing equates the
output with the target by assumption.

**Premises, both explicit:**
* `e.NoRot`: the source profile's bound;
* the **shared bound** `e.depth + 2 ≤ Lower.dispatchFuel`, with `BTreeElab`'s `BTree.depth`.
  This one bound covers both production dispatchers:
  * elaboration (`elabFuncWith_bTree_lowTyped` needs `e.depth ≤ 99999` under
    `Elab.dispatchFuel = 100000`);
  * typed-body lowering (`lowerWith_bTree` needs `e.depth + 2 ≤ Lower.dispatchFuel = 100000`).

  The bound is real, because both dispatchers stop at fuel `100000`. Nothing here claims an
  unbounded `Task.lowerBT`.

**The proof, per located module:**
* **Shell and location inversion.** `sameUpToLoc_boundModuleAst_iff` (`BoundModuleReloc`) writes
  `p` as the located shell `boundModuleAstAt t ls [ib]` with `relocInstr ⟨0, 0⟩ ib =
  relocInstr ⟨0, 0⟩ (e.wax t)`.
* **Elaboration.** `elabFuncWith_bTree_lowTyped` (#9459) runs production `elabFuncWith` at the
  located signature `x_0`, `x_1` and the field's location, in the field context's configuration.
  It returns `[e.typedAt ib 3]`, which is `BTree.LowTyped` under the elaborated store.
* **Typed-body lowering.** `lowerWith_bTree` (#9455) lowers it to exactly `btTcode t e`, from the
  production entry state, which binds `x_0` and `x_1` canonically (`lowerEntry_treeSign_lookup`).
  It allocates no locals.
* **The module.** The located driver `lowerModule_boundModuleAstAt_of` (#9217) runs the module
  passes. Its post-pass conditions hold because `btTcode` has no type references and no
  `ref.func`. Its output, under the identity type-name remap (`remap_bound`), is `btLowered t e`.

**Not claimed:** semantics, bytes, multi-function modules, or rotations. The WAT read-back and
parser lanes are not touched. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The lowering premise of the block subprofile**, for every rotation-free tree within the
shared production fuel bound. -/
theorem lowerBT_of (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hd : e.depth + 2 ≤ Lower.dispatchFuel) : Task.lowerBT t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeLowerAtP.lowerBT_of t e hr hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
