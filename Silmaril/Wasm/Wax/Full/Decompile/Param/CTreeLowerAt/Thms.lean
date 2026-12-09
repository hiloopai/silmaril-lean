module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeLowerAt

@[expose] public section

/-! # The constant-tree lowering obligation, discharged

`lowerCTree_total` discharges `Task.lowerCTree t c` for every constant tree `c`.
Production `Lower.lowerModule` gives
exactly `ctreeLowered t c` on every module `SameUpToLoc` `ctreeAst t c`, including the module
`parseString` returns. Literals of both widths, negative literals and rotations are included.

The proof composes:
* the shell inversion `sameUpToLoc_boundModuleAst_iff` (#9058), since
  `ctreeAst t c = boundModuleAst t [c.wax]`;
* the located driver `lowerModule_boundModuleAstAt_of` (#9217);
* the per-body interface `CTree.typedBody_total`, instantiated at the located context, whose
  `remap` is the identity (`remap_boundFieldCtxAt`, `remap_bound`).

**Boundary.**
* This is the lowering obligation only. The `compileWat` and pipeline compositions also need
  `Task.parseCTree` (parser lane) and are not claimed here.
* The result is structural, not semantic. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Every located constant-tree module lowers to the model, at arbitrary depth. -/
theorem lowerCTree_total (t : Silmaril.Wasm.IntType) (c : CTree t) : Task.lowerCTree t c :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerAtP.lowerCTree_total t c

/-- Bounded compatibility form of `lowerCTree_total`. -/
theorem lowerCTree_of (t : Silmaril.Wasm.IntType) (c : CTree t) (hd : c.toK.elabDepth ≤ 99998) :
    Task.lowerCTree t c :=
  let _ := hd
  lowerCTree_total t c

end Silmaril.Wasm.Wax.Full.Decompile.Param
