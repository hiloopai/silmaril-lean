module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteLowerAt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteLowerAt

@[expose] public section

/-! # The I4 located lowering driver for the all-`i32` `if` model, from the I3 contract

`lowerIT_of_typed` discharges the model's lowering premise `Task.lowerIT c a b` (#9510). It shows
that production `Lower.lowerModule` returns exactly `itLowered c a b` on **every** module
`SameUpToLoc` the decompiled AST `iAst c a b`, so in particular on the module `parseString`
returns. It has three premises:
* `iNoRot c a b`;
* the **shared bound** `iDepth c a b + 2 ≤ Lower.dispatchFuel`;
* the I3 typed-lowering contract `IteLowTyped c a b` (`IteLowerAt.Defs`). This premise is a
  statement about production **typed-body lowering** (`lowerWith` of I2's typed `if` node), not
  a `lowerModule` equality.

**The shared bound covers both dispatchers.**
* Elaboration (#9534) needs `iDepth c a b ≤ 99998`, which is the same bound.
* Lowering from `lowerWith` at `Lower.dispatchFuel = 100000` is I3's: the `if` node at
  `100000` lowers each subtree at `99999`, and `lowerAt_bTree` needs `depth + 2 ≤ 99999`, which
  `max depth + 1 = iDepth ≤ 99998` gives.

**The proof, per located module:**
* **shell and location inversion:** `IteElabFunc.located_of_sameUpToLoc` (#9534) gives
  `p = boundModuleAstAt .i32 ls [i]` with `i` relocation-equal to `iWax c a b`;
* **elaboration:** `IteElabFunc.elabFuncWith_ite_of_reloc` (#9534) at the located signature and
  the field context's configuration;
* **hints and shapes:** `iteNode_of_reloc` gives the subtrees, `BTree.shaped_of_reloc` and
  `BTree.noHints_of_reloc` give their facts, and the `if`'s own hints are empty because they
  relocate to the empty hints (`hints_of_reloc`);
* **typed lowering:** the contract `IteLowTyped`, from the production entry state. That state has
  the canonical bindings (`lowerEntry_treeSign_lookup`) and **no return label** (`retLabel =
  none`, by `rfl`), and the contract assumes exactly these. No locals are allocated;
* **the module:** the located driver `lowerModule_boundModuleAstAt_of` (#9470). Its post-pass
  conditions hold because `iteTopTcode` has no type references and no `ref.func`. Its output,
  under the identity remap, is `oneFuncLowered .i32 (iteTopTcode .i32 c a b) = itLowered c a b`.

**Toward I3's statement.** `iteLowTyped_of_lowAt` derives `IteLowTyped` from `IteLowAt`, a
candidate of I3's natural shape: `lowerAt` at any `N ≥ max depth + 3` on an explicit typed `if`
node with `BTree.LowTyped` parts. It covers two driver-side obligations:
* **`LowTyped` conversion:** the merged bridge `BTree.lowTyped_typedAt`, at I2's exact cell
  offsets `3`, `3 + c.cells + 1` and `3 + c.cells + 1 + a.cells`;
* **fuel packaging:** `lowerWith = lowerAt dispatchFuel`, and the shared bound gives
  `max depth + 3 ≤ dispatchFuel`.

`IteLowAt`'s exact form is pending I3's published theorem.

**Status.** This is the I4 adapter. The unconditional `lowerIT_of (hr) (hd) : Task.lowerIT c a b`
follows once I3 (87f27c86) proves `IteLowTyped`, or an equivalent statement that is then adapted
here. Rotations are excluded (`iNoRot`), as in the model. Nothing here is a semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **I4, conditional on the I3 typed-lowering contract.** -/
theorem lowerIT_of_typed (c a b : BTree) (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) (hI3 : IteLowTyped c a b) :
    Task.lowerIT c a b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteLowerAtP.lowerIT_of_typed c a b hr hd hI3

/-- **The candidate I3 shape gives the driver contract**: `LowTyped` conversion and fuel packaging. -/
theorem iteLowTyped_of_lowAt (c a b : BTree) (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (h : IteLowAt c a b) : IteLowTyped c a b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteLowerAtP.iteLowTyped_of_lowAt c a b hd h

/-- **I4 from the candidate I3 shape.** -/
theorem lowerIT_of_lowAt (c a b : BTree) (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) (h : IteLowAt c a b) : Task.lowerIT c a b :=
  lowerIT_of_typed c a b hr hd (iteLowTyped_of_lowAt c a b hd h)

end Silmaril.Wasm.Wax.Full.Decompile.Param
