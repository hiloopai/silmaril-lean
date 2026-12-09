module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteLowerAt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopLower.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteLowerAt

@[expose] public section

/-! # The I4 located lowering driver for the all-`i32` `if` model

**`lowerIT_of_all`** proves the model's lowering premise `Task.lowerIT c a b` (#9510) for **every**
tree triple, **rotations included**, under the one explicit bound
`iDepth c a b + 2 ≤ Lower.dispatchFuel`. It discharges the typed-body premise with the I3 theorem
`lowerAt_i32_if` (`IteTopLower`), whose statement is `IteLowAt` up to argument order. It does not
assume it. The merged `lowerIT_of`, under `iNoRot`, is a corollary.

**Rotations.** No step needs `iNoRot`:
* the subtrees' shapes come from `BTree.shaped_of_reloc_all` (#9533);
* elaboration is #9534's located `IteElabFunc.elabFuncWith_ite`, which takes shaped subtrees;
* `LowTyped` comes from the shape-generic bridge `BTree.lowTyped_typedAt`, including
  `LowTyped.rot`;
* I3's `lowerAt_i32_if` lowers `LowTyped` subtrees through `lowerAt_bTree`, whose rotation step is
  `KTreesLowerBody.lowerAt_rot`.

A rotation is lowered to exactly `binOp (tnum .i32 o)` after its operands' code, inside `btTcode`
(`lowerIT_rot_representative`).

`lowerIT_of_typed_all` discharges the model's lowering premise `Task.lowerIT c a b` (#9510). It
shows that production `Lower.lowerModule` returns exactly `itLowered c a b` on **every** module
`SameUpToLoc` the decompiled AST `iAst c a b`, so in particular on the module `parseString`
returns. It has two premises:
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
* **hints and shapes:** `iteNode_of_reloc` gives the subtrees, `BTree.shaped_of_reloc_all` and
  `BTree.noHints_of_reloc` give their facts, and the `if`'s own hints are empty because they
  relocate to the empty hints (`hints_of_reloc`);
* **elaboration:** `IteElabFunc.elabFuncWith_ite` (#9534), on the shaped subtrees, at the located
  signature and the field context's configuration;
* **typed lowering:** the contract `IteLowTyped`, from the production entry state. That state has
  the canonical bindings (`lowerEntry_treeSign_lookup`) and **no return label** (`retLabel =
  none`, by `rfl`), and the contract assumes exactly these. No locals are allocated;
* **the module:** the located driver `lowerModule_boundModuleAstAt_of` (#9470). Its post-pass
  conditions hold because `iteTopTcode` has no type references and no `ref.func`. Its output,
  under the identity remap, is `oneFuncLowered .i32 (iteTopTcode .i32 c a b) = itLowered c a b`.

**From I3's statement.** `iteLowTyped_of_lowAt` derives `IteLowTyped` from `IteLowAt`, the shape
of I3's `lowerAt_i32_if`: `lowerAt` at any `N ≥ max depth + 3` on an explicit typed `if` node with
`BTree.LowTyped` parts. It covers two driver-side obligations:
* **`LowTyped` conversion:** the merged bridge `BTree.lowTyped_typedAt`, at I2's exact cell
  offsets `3`, `3 + c.cells + 1` and `3 + c.cells + 1 + a.cells`;
* **fuel packaging:** `lowerWith = lowerAt dispatchFuel`, and the shared bound gives
  `max depth + 3 ≤ dispatchFuel`.

Nothing here is a semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **I4 from the typed-lowering contract, every tree triple** (rotations included). -/
theorem lowerIT_of_typed_all (c a b : BTree) (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hI3 : IteLowTyped c a b) : Task.lowerIT c a b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteLowerAtP.lowerIT_of_typed_all c a b hd hI3

/-- I4 from the typed-lowering contract, under `iNoRot`; a corollary of `lowerIT_of_typed_all`. -/
theorem lowerIT_of_typed (c a b : BTree) (_hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) (hI3 : IteLowTyped c a b) :
    Task.lowerIT c a b :=
  lowerIT_of_typed_all c a b hd hI3

/-- **I3's shape gives the driver contract**: `LowTyped` conversion and fuel packaging. -/
theorem iteLowTyped_of_lowAt (c a b : BTree) (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (h : IteLowAt c a b) : IteLowTyped c a b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteLowerAtP.iteLowTyped_of_lowAt c a b hd h

/-- **I3's statement shape holds** by `lowerAt_i32_if`, for every tree triple. -/
theorem iteLowAt_of_i3 (c a b : BTree) : IteLowAt c a b :=
  fun L T _ _ _ tl el an lst N hc ha hb hloc hret hN =>
    lowerAt_i32_if L T hc ha hb N hN lst hloc hret tl el an

/-- I4 from I3's statement shape, under `iNoRot`. -/
theorem lowerIT_of_lowAt (c a b : BTree) (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) (h : IteLowAt c a b) : Task.lowerIT c a b :=
  lowerIT_of_typed c a b hr hd (iteLowTyped_of_lowAt c a b hd h)

/-- **I4 for every tree triple, rotations included**: the lowering premise of the all-`i32` `if`
model under the shared fuel bound only. The typed-body step is discharged by the I3 theorem
`lowerAt_i32_if`. A rotation lowers through `BTree.LowTyped.rot` and `KTreesLowerBody.lowerAt_rot`
to `binOp (tnum .i32 o)` inside `btTcode` (see `lowerIT_rot_representative`). -/
theorem lowerIT_of_all (c a b : BTree) (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) :
    Task.lowerIT c a b :=
  lowerIT_of_typed_all c a b hd (iteLowTyped_of_lowAt c a b hd (iteLowAt_of_i3 c a b))

/-- **I4** under `iNoRot` and the shared fuel bound (the merged statement); a corollary of
`lowerIT_of_all`. -/
theorem lowerIT_of (c a b : BTree) (_hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) : Task.lowerIT c a b :=
  lowerIT_of_all c a b hd

/-! ## Kernel-checked representative: a rotated condition -/

/-- The condition `x_0.rotl(x_1)`, a rotation. -/
def itRotC : BTree := .bin .rotl (.local 0) (.local 1)

/-- **A rotated condition lowers exactly.** `if x_0.rotl(x_1) => i32 { x_0 } else { x_1 }` is
outside `iNoRot`. Production `Lower.lowerModule` returns `itLowered` on every located parse, and its
body is exactly `local.get $x_0; local.get $x_1; i32.rotl; if (result i32) local.get $x_0 else
local.get $x_1 end`. -/
theorem lowerIT_rot_representative :
    iNoRot itRotC (.local 0) (.local 1) = false ∧
    iteTopTcode .i32 itRotC (.local 0) (.local 1) =
      [.localGet (.id (Convert.localName 0)), .localGet (.id (Convert.localName 1)),
        .binOp (tnum .i32 .rotl),
        .if none (some (.valType (tval .i32))) [.localGet (.id (Convert.localName 0))]
          [.localGet (.id (Convert.localName 1))]] ∧
    Task.lowerIT itRotC (.local 0) (.local 1) :=
  ⟨by decide, rfl, lowerIT_of_all _ _ _ (by decide)⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
