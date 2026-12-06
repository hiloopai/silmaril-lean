module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeGlobals

@[expose] public section

/-! # Owner and non-owner globals formulas agree on the operator tree, for one shared `envOut`

`Lower.lowerModuleAll m opts` builds one `FieldCtx` `C` with `scopeImports := envOut.globals`,
runs the globals pass `pre ← lowerFields { C with globalsOnly := true } m { env := envOut }`,
then runs the second pass in `{ C with allDefined := pre.defined, allGlobals := pre.env.globals }`
from `{ env := envOut }`. For `m = treeAst t e`, every tree and width:

* `lowerFields_globals_treeAst`: a successful globals pass leaves `defined = []` and the
  environment unchanged;
* `treeAst_driver_globals`: in that context, fed the **same** `envOut` and a successful pass
  `pre`, the owner-mode elaboration globals
  `rollingGlobals C.scopeImports C.selection C.allDefined` (`Lower.FuncOwner.lowerField_func_owner`)
  equal the non-owner ones, `st.env.globals ++ later C.allGlobals`
  (`Lower.FuncOwner.lowerField_func_noOwner`). This discharges the `hglob` premise of
  `Lower.FuncOwner.lowerField_func_owner_dropProv` on the driver path.

**Claimed: the globals equality only.** The driver's `C` still differs by owner mode:
with owner scopes, `cfg := cfgOf (flattenSelected os.primary m)`, `selection := os.primary`,
`run := os.topRun`, and `envOut` is collected from the primary run with
`selection := os.primary`. Without owner scopes, `cfg := cfgOf flat`, `selection := fun _ => none`,
`run := 0` and `envOut := env0`. Those inputs reach `Elab.run`, so nothing here says the two
elaborations agree.

**Scope of the equality.** The theorems take one `C` and one `envOut` as parameters. They
assume only a successful globals pass `pre` from `{ env := envOut }` and
`C.scopeImports = envOut.globals`, which holds by construction in `lowerModuleAll`. They
compare the two globals *formulas* on that single `envOut`. They do not compare the two
separately collected `envOut` values of the two owner modes, and they do not show that the
globals pass succeeds. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Lower

theorem lowerFields_globals_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) (C : FieldCtx)
    (E : Elab.ModuleEnv) (pre : FieldState) (hg : C.globalsOnly = true)
    (h : lowerFields C (treeAst t e) { env := E } = .ok pre) :
    pre.defined = [] ∧ pre.env = E :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeGlobals.lowerFields_globals_treeAst
    t e C E pre hg h

theorem treeAst_driver_globals (t : Silmaril.Wasm.IntType) (e : OpTree) (C : FieldCtx)
    (E : Elab.ModuleEnv) (pre : FieldState)
    (hpre : lowerFields { C with globalsOnly := true } (treeAst t e) { env := E } = .ok pre)
    (hscope : C.scopeImports = E.globals) :
    rollingGlobals C.scopeImports C.selection pre.defined =
      E.globals ++ pre.env.globals.filter fun (g, _, _) => !(E.globals.any (·.1 == g)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeGlobals.treeAst_driver_globals
    t e C E pre hpre hscope

end Silmaril.Wasm.Wax.Full.Decompile.Param
