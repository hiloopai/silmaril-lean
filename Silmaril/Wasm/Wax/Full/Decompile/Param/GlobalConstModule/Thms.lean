module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstModule

@[expose] public section

/-! # Production module lowering of the located constant-global module: theorems

For every literal `b` and independent locations `ls`, `gl`:

* `lowerModuleAll_gConstAstAt_passes`: production `Lower.lowerModuleAll (gConstAstAt b ls gl) {}`
  runs the two field passes from the module's own `collectEnv` environment `constEnv`, in the
  context `gConstFieldCtxAt b ls gl` that it builds, followed by the post-pass `postPassOf`.
  Splice expansion, the module checks, conditional flattening, the feature checks and the
  compact-import settings are each computed for this module.
* `postPass_gConstFieldsState`: the post-pass on the second pass's state. It finds no rec-reuse
  sentinel and synthesizes no fields, the reordering is the identity, and the provenance is
  complete.
* `lowerModuleAll_gConstAstAt`: the whole result is `gConstLowered (intSpelling b)` (#8938) with
  provenance `[leaf 0, leaf 0, func 0 …]`, complete, and no forms.
* `lowerModule_gConstAstAt`, `lowerModule_gConstAst`: production `Lower.lowerModule` returns
  `gConstLowered (intSpelling b)`, at any locations and at the decompiler's own AST.

No premise remains: the context, environment, elaboration and post-pass are all production
computations. Composition with the source prefix (#8941) and resolve (#8938) is not stated here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem lowerModuleAll_gConstAstAt_passes (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) :
    Lower.lowerModuleAll (gConstAstAt b ls gl) {} = (do
      let pre ← Lower.lowerFields { gConstFieldCtxAt b ls gl with globalsOnly := true }
        (gConstAstAt b ls gl) { env := constEnv }
      let st ← Lower.lowerFields
        { gConstFieldCtxAt b ls gl with allDefined := pre.defined, allGlobals := pre.env.globals }
        (gConstAstAt b ls gl) { env := constEnv }
      postPassOf (gConstFieldCtxAt b ls gl).info.remap st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstModule.passes_g b ls gl

theorem postPass_gConstFieldsState (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs)
    (C : Lower.FieldCtx) (hC : C.info.remap = (gConstFieldCtxAt b ls gl).info.remap)
    (hrun : C.run = 0) :
    postPassOf (gConstFieldCtxAt b ls gl).info.remap (gConstFieldsState b gl C constEnv) =
      .ok (gConstLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstModule.postPass_g b ls gl C hC hrun

theorem lowerModuleAll_gConstAstAt (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) :
    Lower.lowerModuleAll (gConstAstAt b ls gl) {} =
      .ok (gConstLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstModule.lowerModuleAll_g b ls gl

theorem lowerModule_gConstAstAt (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) :
    Lower.lowerModule (gConstAstAt b ls gl) = .ok (gConstLowered (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstModule.lowerModule_g b ls gl

theorem lowerModule_gConstAst (b : BitVec 32) :
    Lower.lowerModule (gConstAst b) = .ok (gConstLowered (Decompile.Literal.intSpelling b)) := by
  rw [← gConstAstAt_dummy]; exact lowerModule_gConstAstAt b .dummy .dummy

end Silmaril.Wasm.Wax.Full.Decompile.Param
