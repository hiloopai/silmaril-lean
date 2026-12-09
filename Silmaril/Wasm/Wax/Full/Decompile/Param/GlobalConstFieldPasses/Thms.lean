module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstGetElab.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstFieldPasses

@[expose] public section

/-! # The assembled field passes of the located constant-global module: theorems

Production `lowerFields` on `gConstAstAt b ls gl`, for every `b` and independent locations
`ls`, `gl`, with the initializer's checked elaboration (#8981) substituted into the two passes
(#8970) and the function step (#8956, #8962):

* `firstPass_cfg`: the globals-only pass returns `gConstPrefixState b C E`.
* `secondPass_cfg`: the second pass returns `gConstFieldsState b gl C E`. The function body's
  lookup of `g_0` is the registered one, derived by `gConstPrefix_lookup`.
* `firstPass_default`, `secondPass_default`: the same with the context's options equal to the
  defaults `{}`, which is what `Lower.lowerModule` passes. These have no owner scopes and no form
  collection.

**Remaining premises, about the field context that `lowerModuleAll` builds:**
* `C.cfg = Elab.configWith fr cd`;
* `C.lanes = Lower.lanesWith L`;
* the second pass's `C.globalsOnly = false`;
* the starting environment `E` does not bind `g_0`.

Module assembly is not covered: building `C` and `E`, the post-pass and the final module. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

theorem firstPass_cfg (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false) :
    lowerFields { C with globalsOnly := true } (gConstAstAt b ls gl) { env := E } =
      .ok (gConstPrefixState b C E) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses.firstPass_cfg b ls gl C E fr cd hcfg
    hforms

theorem secondPass_cfg (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool) (L : GC.LEnv)
    (hcfg : C.cfg = configWith fr cd) (hL : C.lanes = lanesWith L)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false)
    (hforms : C.opts.collectForms = false) (hE : E.globals.lookup "g_0" = none) :
    lowerFields C (gConstAstAt b ls gl) { env := E } = .ok (gConstFieldsState b gl C E) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses.secondPass_cfg b ls gl C E fr cd L
    hcfg hL hown hg hforms hE

theorem firstPass_default (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hopts : C.opts = {}) :
    lowerFields { C with globalsOnly := true } (gConstAstAt b ls gl) { env := E } =
      .ok (gConstPrefixState b C E) :=
  firstPass_cfg b ls gl C E fr cd hcfg (by rw [hopts])

theorem secondPass_default (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool) (L : GC.LEnv)
    (hcfg : C.cfg = configWith fr cd) (hL : C.lanes = lanesWith L) (hopts : C.opts = {})
    (hg : C.globalsOnly = false) (hE : E.globals.lookup "g_0" = none) :
    lowerFields C (gConstAstAt b ls gl) { env := E } = .ok (gConstFieldsState b gl C E) :=
  secondPass_cfg b ls gl C E fr cd L hcfg hL (by rw [hopts]) hg (by rw [hopts]) hE

end Silmaril.Wasm.Wax.Full.Decompile.Param
