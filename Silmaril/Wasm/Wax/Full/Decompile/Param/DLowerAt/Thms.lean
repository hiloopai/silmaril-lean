module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLowerAt

@[expose] public section

/-! # `Task.lowerD`: the declared-local lowering premise, discharged

`lowerD_of` proves `Task.lowerD f` when every write's value is rotation-free and within the
production fuel. Production `Lower.lowerModule` then gives exactly `dLowered f` on every module
`SameUpToLoc` the decompiled AST `xtreesAstL [("run", f.toX)]`, which includes the module
`parseString` returns. The proof:

* `DFn`'s `ast_d` writes the AST as the bound shell around the body: the declarations, the
  writes, then the read.
* The shell inversion `sameUpToLoc_boundModuleAst_iff` gives the located shell around a relocated
  body. That body splits into `DeclShaped` declarations, `SetLocal` writes and a `GetLocal` read
  (`declShaped_of_reloc`, `setLocal_of_reloc`, `getLocal_of_reloc`).
* For the located driver `lowerModule_boundModuleAstAt_of` (#9217):
  * `hel` is `elabFuncWith_d`;
  * `hcode` is `mapM_d_code`, with `dTcode f` as the flattened code.

  The final lowering state's `allocated.reverse` is `dLocals f` (#9313). The post-pass
  conditions follow from `DResolve`'s `mem_d`/`preorder_d`/`filterMap_d` and the locals' integer
  type. The located remapping equals the unlocated one, so the output is `dLowered f`.

`pipeline_d`: production `RoundTrip.pipeline (dMod f) = .ok (dMod f)`, by `pipeline_d_of` (#8897).

**Bounds, all explicit:**
* every write's value: `NoRot` and `depth ≤ 99997`;
* `DFn`'s own `bounded : 2 + nl < 2 ^ 32` (used by `pipeline_d_of`'s resolution).

The production fuel is `100000`. `readAfterWrite` is not used: integer locals have a default
value. The round trip is structural; there is no semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The declared-local lowering premise**, for rotation-free writes within the production
fuel. -/
theorem lowerD_of (f : DFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) : Task.lowerD f :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDLowerAt.lowerD_of f hwr hwd

/-- **The production pipeline returns the declared-local module.** -/
theorem pipeline_d (f : DFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) : RoundTrip.pipeline (dMod f) = .ok (dMod f) :=
  pipeline_d_of f (lowerD_of f hwr hwd)

end Silmaril.Wasm.Wax.Full.Decompile.Param
