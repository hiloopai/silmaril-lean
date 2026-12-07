module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeLowerAt

@[expose] public section

/-! # The constant-tree lowering obligation, discharged

`lowerCTree_of` discharges `Task.lowerCTree t c` for every constant tree `c` whose `KTree`
embedding `c.toK` has elaboration depth at most `99998`. Production `Lower.lowerModule` gives
exactly `ctreeLowered t c` on every module `SameUpToLoc` `ctreeAst t c`, including the module
`parseString` returns. Literals of both widths, negative literals and rotations are included.

The proof composes:
* the shell inversion `sameUpToLoc_boundModuleAst_iff` (#9058), since
  `ctreeAst t c = boundModuleAst t [c.wax]`;
* the located driver `lowerModule_boundModuleAstAt_of` (#9217);
* the per-body interface `CTree.typedBody` (#9250), instantiated at the located context, whose
  `remap` is the identity (`remap_boundFieldCtxAt`, `remap_bound`).

**Boundary.**
* The depth bound is genuine: production elaboration and lowering stop at fuel `100000`.
* This is the lowering obligation only. The `compileWat` and pipeline compositions are in
  `CTreeRoundTrip`: their parser premise is `parseCTree_holds` (`CTreeParseBack`), so they need only
  the depth bound.
* The result is structural, not semantic. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The constant-tree lowering obligation**, within production fuel. -/
theorem lowerCTree_of (t : Silmaril.Wasm.IntType) (c : CTree t) (hd : c.toK.elabDepth ≤ 99998) :
    Task.lowerCTree t c :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerAtP.lowerCTree_of t c hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
